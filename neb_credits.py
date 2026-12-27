"""
CMP Net Energy Billing (NEB) Credit Expiration Tracker
------------------------------------------------------
Reads Central Maine Power (CMP) PDF invoices ("Your Generation Details" table),
combines and deduplicates overlapping 13-period tables, checks for billing gaps,
runs an independent 12-billing-cycle FIFO expiration model anchored at the oldest
zero-bank billing period, verifies calculated Unused Expired Credits and Banked
Generation against CMP's figures, and forecasts credits nearing expiration.

Run inside uv environment:
    cd C:\\Users\\johni\\Python_UV_VENVs\\NEB_Credits
    uv run python .\\neb_credits.py
"""


from __future__ import annotations

import calendar
import copy
import csv
import itertools
import re
import sys
from collections import defaultdict, deque
from dataclasses import dataclass, field
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import pdfplumber
from PySide6.QtCore import Qt
from PySide6.QtGui import QColor, QFont
from PySide6.QtWidgets import (
    QAbstractItemView,
    QApplication,
    QDialog,
    QDialogButtonBox,
    QFileDialog,
    QFrame,
    QGridLayout,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QLineEdit,
    QMainWindow,
    QMessageBox,
    QPlainTextEdit,
    QPushButton,
    QSpinBox,
    QSplitter,
    QTableWidget,
    QTableWidgetItem,
    QTabWidget,
    QVBoxLayout,
    QWidget,
)

from PySide6.QtGui import QIcon

def main() -> int:
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    
    # Set app-wide taskbar & window icon
    icon_path = Path(__file__).parent / "neb_credits.ico"
    if icon_path.exists():
        app.setWindowIcon(QIcon(str(icon_path)))
    
    # Optional Windows taskbar grouping fix
    import ctypes
    myappid = "CMP.NEBCredits.Tracker.v1"
    ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(myappid)


# ---------------------------------------------------------------------------
# Data Models
# ---------------------------------------------------------------------------

@dataclass
class BillingPeriodRecord:
    start_date: date
    end_date: date
    period_str: str
    usage: float
    self_gen: float
    allocated_gen: float
    banked_gen: float
    cmp_expired: float
    source_file: str
    has_allocated_col: bool = False

    @property
    def total_gen(self) -> float:
        return self.self_gen + self.allocated_gen

    @property
    def net_gen(self) -> float:
        """Positive = surplus to bank; negative = deficit to draw from bank."""
        return self.total_gen - self.usage

    @property
    def key(self) -> Tuple[date, date]:
        return (self.start_date, self.end_date)


@dataclass
class PdfParseResult:
    file_path: Path
    records: List[BillingPeriodRecord] = field(default_factory=list)
    has_allocated_col: bool = False
    page_number: Optional[int] = None
    warnings: List[str] = field(default_factory=list)
    raw_section_text: str = ""
    error: Optional[str] = None


@dataclass
class BillingGap:
    prev_record: BillingPeriodRecord
    next_record: BillingPeriodRecord
    missing_start: date
    missing_end: date
    gap_days: int
    approx_missing_periods: int


@dataclass
class CreditTranche:
    earned_idx: int
    earned_period: str
    earned_start: date
    earned_end: date
    original_kwh: float
    remaining_kwh: float


@dataclass
class SimulationRow:
    index: int
    record: BillingPeriodRecord
    is_pre_anchor: bool
    is_anchor: bool
    consumed_from_bank: float = 0.0
    added_to_bank: float = 0.0
    calc_banked: Optional[float] = None
    calc_expired: Optional[float] = None
    expired_breakdown: List[Tuple[str, float]] = field(default_factory=list)
    bank_match: Optional[bool] = None
    expired_match: Optional[bool] = None


@dataclass
class SimulationResult:
    rows: List[SimulationRow]
    anchor_idx: Optional[int]
    inferred_zero_before_first: bool
    active_tranches: List[CreditTranche]
    verified_periods: int
    expired_matches: int
    banked_matches: int
    total_cmp_expired: float
    total_calc_expired: float
    all_expired_match: bool
    all_banked_match: bool


@dataclass
class ForecastStep:
    cycle_offset: int
    est_start: date
    est_end: date
    est_period_str: str
    est_net_kwh: float
    bank_change_kwh: float
    ending_bank_kwh: float
    expiring_kwh: float
    expiring_sources: List[Tuple[str, float]]


# ---------------------------------------------------------------------------
# Date & Formatting Helpers
# ---------------------------------------------------------------------------

DATE_RANGE_RE = re.compile(
    r"(\d{1,2}/\d{1,2}/\d{2,4})\s*[-–—]\s*(\d{1,2}/\d{1,2}/\d{2,4})"
)
SINGLE_DATE_RE = re.compile(r"^\d{1,2}/\d{1,2}/\d{2,4}$")
NUMERIC_TOKEN_RE = re.compile(r"^\(?[+-]?\d{1,3}(?:,\d{3})*(?:\.\d+)?\)?$|^\(?[+-]?\d+(?:\.\d+)?\)?$")
DASH_ZERO_RE = re.compile(r"^[-–—]+$|^N/?A$", re.IGNORECASE)

PROSE_SKIP_KEYWORDS = (
    "definitions",
    "explanations",
    "you can find",
    "cmpco.com",
    "project sponsor",
    "following",
    "for more information",
)


def parse_date_str(raw: str) -> date:
    raw = raw.strip()
    for fmt in ("%m/%d/%Y", "%m/%d/%y"):
        try:
            return datetime.strptime(raw, fmt).date()
        except ValueError:
            continue
    raise ValueError(f"Unrecognized date format: {raw!r}")


def add_months(d: date, months: int) -> date:
    total = (d.year * 12 + (d.month - 1)) + months
    year = total // 12
    month = (total % 12) + 1
    day = min(d.day, calendar.monthrange(year, month)[1])
    return date(year, month, day)


def fmt_kwh(val: Optional[float]) -> str:
    if val is None:
        return "—"
    if abs(val - round(val)) < 1e-6:
        return f"{int(round(val)):,}"
    return f"{val:,.2f}"


def fmt_signed_kwh(val: Optional[float]) -> str:
    if val is None:
        return "—"
    prefix = "+" if val > 1e-6 else ""
    if abs(val - round(val)) < 1e-6:
        return f"{prefix}{int(round(val)):,}"
    return f"{prefix}{val:,.2f}"


def parse_number(text: str) -> Optional[float]:
    t = text.strip()
    if "%" in t:
        return None
    if DASH_ZERO_RE.match(t):
        return 0.0
    if not NUMERIC_TOKEN_RE.match(t):
        return None
    negative = t.startswith("(") and t.endswith(")")
    cleaned = t.strip("()").replace(",", "")
    val = float(cleaned)
    return -val if negative else val


def nearly_equal(a: float, b: float, tol: float = 1e-4) -> bool:
    return abs(a - b) <= tol


# ---------------------------------------------------------------------------
# CMP PDF Parser (pdfplumber word-geometry based)
# ---------------------------------------------------------------------------

def _group_words_into_lines(words: List[dict], y_tolerance: float = 3.5) -> List[List[dict]]:
    """Group pdfplumber word dicts into visual lines ordered top-to-bottom, left-to-right."""
    if not words:
        return []
    sorted_words = sorted(words, key=lambda w: (round(w["top"], 1), w["x0"]))
    lines: List[List[dict]] = []
    current_line: List[dict] = [sorted_words[0]]
    current_top = sorted_words[0]["top"]

    for w in sorted_words[1:]:
        if abs(w["top"] - current_top) <= y_tolerance:
            current_line.append(w)
        else:
            current_line.sort(key=lambda item: item["x0"])
            lines.append(current_line)
            current_line = [w]
            current_top = w["top"]

    if current_line:
        current_line.sort(key=lambda item: item["x0"])
        lines.append(current_line)
    return lines


def _line_text(line: List[dict]) -> str:
    return " ".join(w["text"] for w in line)


def _extract_date_range_from_line(line: List[dict]) -> Optional[Tuple[date, date, str, float]]:
    """
    Find a CMP billing period date range inside a visual line.
    Returns (start_date, end_date, formatted_str, rightmost_x1) or None.
    Handles both single-token '03/11/23-04/11/23' and split tokens '03/11/23', '-', '04/11/23'.
    """
    # Pass 1: Single word contains the full date range
    for w in line:
        m = DATE_RANGE_RE.search(w["text"])
        if m:
            s_dt = parse_date_str(m.group(1))
            e_dt = parse_date_str(m.group(2))
            return s_dt, e_dt, f"{s_dt.strftime('%m/%d/%Y')} - {e_dt.strftime('%m/%d/%Y')}", float(w["x1"])

    # Pass 2: Date range split across 2 or 3 adjacent words
    for idx in range(len(line)):
        for span in (2, 3):
            if idx + span > len(line):
                continue
            chunk = " ".join(w["text"] for w in line[idx : idx + span])
            m = DATE_RANGE_RE.search(chunk)
            if m:
                s_dt = parse_date_str(m.group(1))
                e_dt = parse_date_str(m.group(2))
                right_x1 = float(line[idx + span - 1]["x1"])
                return s_dt, e_dt, f"{s_dt.strftime('%m/%d/%Y')} - {e_dt.strftime('%m/%d/%Y')}", right_x1

    return None


def _detect_header_columns(header_lines: List[List[dict]]) -> Dict[str, Tuple[float, float]]:
    """
    Inspect wrapped header lines to detect canonical CMP numeric column x-spans:
    usage, self_gen, allocated_gen (optional), banked_gen, expired.
    """
    col_words: Dict[str, List[dict]] = defaultdict(list)
    generation_words: List[dict] = []

    for line in header_lines:
        txt_lower = _line_text(line).lower()
        if any(skip in txt_lower for skip in PROSE_SKIP_KEYWORDS):
            continue
        for w in line:
            t = re.sub(r"[^a-z-]", "", w["text"].lower())
            if not t:
                continue
            if t.startswith("usage"):
                col_words["usage"].append(w)
            elif t.startswith("self"):
                col_words["self_gen"].append(w)
            elif t.startswith("alloc"):
                col_words["allocated_gen"].append(w)
            elif t.startswith("bank"):
                col_words["banked_gen"].append(w)
            elif t.startswith("unused") or t.startswith("expired") or t.startswith("credit"):
                col_words["expired"].append(w)
            elif t.startswith("generat"):
                generation_words.append(w)

    # Expand self_gen / allocated_gen / banked_gen x-spans with any "Generation" word aligned below them
    spans: Dict[str, Tuple[float, float]] = {}
    for col, wlist in col_words.items():
        spans[col] = (min(w["x0"] for w in wlist), max(w["x1"] for w in wlist))

    gen_cols = [c for c in ("self_gen", "allocated_gen", "banked_gen") if c in spans]
    for gw in generation_words:
        if not gen_cols:
            break
        g_xc = 0.5 * (gw["x0"] + gw["x1"])
        nearest = min(gen_cols, key=lambda c: abs(g_xc - 0.5 * (spans[c][0] + spans[c][1])))
        if abs(g_xc - 0.5 * (spans[nearest][0] + spans[nearest][1])) < 45.0:
            spans[nearest] = (min(spans[nearest][0], gw["x0"]), max(spans[nearest][1], gw["x1"]))

    return spans


def _map_tokens_to_columns(
    tokens: List[Tuple[float, float]],
    ordered_cols: List[Tuple[str, float]],
) -> Dict[str, float]:
    """
    Map extracted (x_center, numeric_value) tokens to ordered (col_name, col_xc) columns.
    - If token count equals column count: exact left-to-right 1:1 mapping.
    - If fewer tokens (blank cells in table): optimal monotonic x-distance assignment.
    - If more tokens than expected: pick subset of tokens closest to each column.
    """
    result = {col_name: 0.0 for col_name, _ in ordered_cols}
    n_tok = len(tokens)
    n_col = len(ordered_cols)

    if n_tok == 0 or n_col == 0:
        return result

    if n_tok == n_col:
        for (col_name, _), (_, val) in zip(ordered_cols, tokens):
            result[col_name] = val
        return result

    if n_tok < n_col:
        # Optimal strictly-increasing column selection minimizing total x-center error
        best_cost = float("inf")
        best_combo: Optional[Tuple[int, ...]] = None
        for combo in itertools.combinations(range(n_col), n_tok):
            cost = sum(
                abs(tokens[i][0] - ordered_cols[col_idx][1])
                for i, col_idx in enumerate(combo)
            )
            if cost < best_cost:
                best_cost = cost
                best_combo = combo
        if best_combo is not None:
            for i, col_idx in enumerate(best_combo):
                result[ordered_cols[col_idx][0]] = tokens[i][1]
        return result

    # More tokens than columns: pick the monotonic subset of tokens closest to columns
    best_cost = float("inf")
    best_tok_combo: Optional[Tuple[int, ...]] = None
    for tok_combo in itertools.combinations(range(n_tok), n_col):
        cost = sum(
            abs(tokens[tok_idx][0] - ordered_cols[i][1])
            for i, tok_idx in enumerate(tok_combo)
        )
        if cost < best_cost:
            best_cost = cost
            best_tok_combo = tok_combo
    if best_tok_combo is not None:
        for i, tok_idx in enumerate(best_tok_combo):
            result[ordered_cols[i][0]] = tokens[tok_idx][1]
    return result


def parse_cmp_pdf(pdf_path: Path) -> PdfParseResult:
    """Locate and parse the 'Your Generation Details' table from a CMP PDF invoice."""
    res = PdfParseResult(file_path=pdf_path)

    try:
        with pdfplumber.open(pdf_path) as pdf:
            for page_idx, page in enumerate(pdf.pages, start=1):
                words = page.extract_words(
                    keep_blank_chars=False,
                    use_text_flow=False,
                    extra_attrs=[],
                )
                lines = _group_words_into_lines(words, y_tolerance=3.5)

                # Locate "Your Generation Details" heading
                section_idx: Optional[int] = None
                for i, line in enumerate(lines):
                    if "your generation details" in _line_text(line).lower():
                        section_idx = i
                        break

                if section_idx is None:
                    continue

                res.page_number = page_idx

                # Capture raw section preview for troubleshooting tab
                preview_end = min(len(lines), section_idx + 28)
                res.raw_section_text = "\n".join(_line_text(l) for l in lines[section_idx:preview_end])

                # Find the first data row (a line containing a billing period date range)
                first_data_idx: Optional[int] = None
                for i in range(section_idx + 1, min(len(lines), section_idx + 14)):
                    if _extract_date_range_from_line(lines[i]) is not None:
                        first_data_idx = i
                        break

                if first_data_idx is None:
                    res.warnings.append(
                        f"Found 'Your Generation Details' on page {page_idx}, "
                        "but no billing period date rows immediately below it."
                    )
                    continue

                header_lines = lines[section_idx + 1 : first_data_idx]
                col_spans = _detect_header_columns(header_lines)

                # Determine whether Allocated Generation column is present
                has_allocated = "allocated_gen" in col_spans
                res.has_allocated_col = has_allocated

                # Build ordered column list; if a header word wasn't recognized cleanly,
                # fall back to canonical CMP column ordering.
                canonical_order = (
                    ["usage", "self_gen", "allocated_gen", "banked_gen", "expired"]
                    if has_allocated
                    else ["usage", "self_gen", "banked_gen", "expired"]
                )

                if all(c in col_spans for c in canonical_order):
                    ordered_cols = sorted(
                        [(c, 0.5 * (col_spans[c][0] + col_spans[c][1])) for c in canonical_order],
                        key=lambda item: item[1],
                    )
                else:
                    missing_hdrs = [c for c in canonical_order if c not in col_spans]
                    res.warnings.append(
                        f"Some header labels were inferred positionally ({', '.join(missing_hdrs)})."
                    )
                    # Synthetic evenly spaced x-centers fallback
                    ordered_cols = [(c, float(idx * 100)) for idx, c in enumerate(canonical_order)]

                # Extract consecutive data rows
                non_data_streak = 0
                for i in range(first_data_idx, len(lines)):
                    line = lines[i]
                    line_txt_lower = _line_text(line).lower()

                    if any(
                        stop in line_txt_lower
                        for stop in ("project sponsor", "total", "account summary", "page ")
                    ) and res.records:
                        break

                    date_info = _extract_date_range_from_line(line)
                    if date_info is None:
                        non_data_streak += 1
                        if non_data_streak >= 2 or len(res.records) >= 13:
                            break
                        continue

                    non_data_streak = 0
                    s_dt, e_dt, period_str, date_x1 = date_info

                    # Extract numeric tokens strictly to the right of the billing period
                    num_tokens: List[Tuple[float, float]] = []
                    for w in line:
                        if float(w["x0"]) < date_x1 - 2.0:
                            continue
                        val = parse_number(w["text"])
                        if val is not None:
                            xc = 0.5 * (float(w["x0"]) + float(w["x1"]))
                            num_tokens.append((xc, val))

                    if not num_tokens:
                        res.warnings.append(f"Row {period_str}: no numeric values found; skipped.")
                        continue

                    if len(num_tokens) != len(ordered_cols):
                        res.warnings.append(
                            f"Row {period_str}: found {len(num_tokens)} values for "
                            f"{len(ordered_cols)} columns; mapped by x-position."
                        )

                    mapped = _map_tokens_to_columns(num_tokens, ordered_cols)
                    res.records.append(
                        BillingPeriodRecord(
                            start_date=s_dt,
                            end_date=e_dt,
                            period_str=period_str,
                            usage=mapped.get("usage", 0.0),
                            self_gen=mapped.get("self_gen", 0.0),
                            allocated_gen=mapped.get("allocated_gen", 0.0) if has_allocated else 0.0,
                            banked_gen=mapped.get("banked_gen", 0.0),
                            cmp_expired=mapped.get("expired", 0.0),
                            source_file=pdf_path.name,
                            has_allocated_col=has_allocated,
                        )
                    )

                if res.records:
                    break  # Found and parsed the table on this page

            if not res.records and res.error is None:
                res.error = "No 'Your Generation Details' table found in this PDF."
    except Exception as exc:
        res.error = f"Failed to read PDF: {exc}"

    return res


# ---------------------------------------------------------------------------
# Combining, Deduplicating, Gap Detection & FIFO Engine
# ---------------------------------------------------------------------------

def combine_and_deduplicate(
    parse_results: List[PdfParseResult],
) -> Tuple[List[BillingPeriodRecord], int, List[str]]:
    """
    Combine rows from all invoices, eliminating duplicate billing periods.
    Invoices are processed oldest-to-newest (by latest billing end_date) so that if CMP
    ever revised an earlier period on a subsequent invoice, the newer figure wins and
    the difference is logged.
    """
    valid_results = [r for r in parse_results if r.records]
    valid_results.sort(key=lambda r: max(rec.end_date for rec in r.records))

    by_key: Dict[Tuple[date, date], BillingPeriodRecord] = {}
    duplicates_merged = 0
    merge_notes: List[str] = []

    for p_res in valid_results:
        for rec in p_res.records:
            k = rec.key
            if k not in by_key:
                by_key[k] = rec
            else:
                duplicates_merged += 1
                prev = by_key[k]
                diffs = []
                for field_name in ("usage", "self_gen", "allocated_gen", "banked_gen", "cmp_expired"):
                    v_old = getattr(prev, field_name)
                    v_new = getattr(rec, field_name)
                    if not nearly_equal(v_old, v_new):
                        diffs.append(f"{field_name}: {fmt_kwh(v_old)} -> {fmt_kwh(v_new)}")
                if diffs:
                    merge_notes.append(
                        f"Updated overlapping period {rec.period_str} using newer invoice "
                        f"'{rec.source_file}' (replacing '{prev.source_file}'): {', '.join(diffs)}"
                    )
                    by_key[k] = rec

    sorted_records = sorted(by_key.values(), key=lambda r: (r.start_date, r.end_date))
    return sorted_records, duplicates_merged, merge_notes


def detect_billing_gaps(records: List[BillingPeriodRecord], max_allowed_gap_days: int = 5) -> List[BillingGap]:
    """
    Detect missing billing periods between consecutive records.
    Normal CMP cycles connect with next.start_date == prev.end_date + 1 day (0-2 days).
    Anything exceeding max_allowed_gap_days indicates at least one missing billing period.
    """
    gaps: List[BillingGap] = []
    for prev_rec, next_rec in zip(records, records[1:]):
        gap_days = (next_rec.start_date - prev_rec.end_date).days - 1
        if gap_days > max_allowed_gap_days:
            missing_start = prev_rec.end_date + timedelta(days=1)
            missing_end = next_rec.start_date - timedelta(days=1)
            approx_months = max(1, round(gap_days / 30.44))
            gaps.append(
                BillingGap(
                    prev_record=prev_rec,
                    next_record=next_rec,
                    missing_start=missing_start,
                    missing_end=missing_end,
                    gap_days=gap_days,
                    approx_missing_periods=approx_months,
                )
            )
    return gaps


def run_fifo_simulation(records: List[BillingPeriodRecord]) -> SimulationResult:
    """
    Run CMP's 12-billing-cycle FIFO credit engine starting at the oldest billing
    period with Banked Generation == 0.

    Order of operations within each billing period i (per CMP CNEBA & NEB rules):
      1. Current-period generation (Self-Generation + Allocated Generation) offsets
         current-period Usage.
      2. If net < 0 (deficit): draw from the oldest banked credit tranches first (FIFO).
      3. If net > 0 (surplus): append a new tranche to the back of the FIFO queue.
      4. At the conclusion of period i: any remaining credits earned 12 billing periods
         ago (i - tranche.earned_idx >= 12) expire and are recorded as Unused Expired Credits.
    """
    anchor_idx: Optional[int] = None
    for idx, rec in enumerate(records):
        if nearly_equal(rec.banked_gen, 0.0):
            anchor_idx = idx
            break

    # Check whether the oldest period algebraically implies a zero prior bank
    inferred_zero_before_first = False
    if anchor_idx is None and records:
        r0 = records[0]
        implied_prev_bank = r0.banked_gen + r0.cmp_expired - r0.net_gen
        if nearly_equal(implied_prev_bank, 0.0):
            inferred_zero_before_first = True

    sim_rows: List[SimulationRow] = []
    queue: deque[CreditTranche] = deque()

    # If no zero-bank anchor exists, seed the FIFO queue so the user can still inspect
    # the loaded data (flagged clearly as unanchored in the UI).
    if anchor_idx is None:
        if inferred_zero_before_first:
            start_sim_idx = 0
        else:
            start_sim_idx = 1
            if records:
                r0 = records[0]
                sim_rows.append(
                    SimulationRow(
                        index=0,
                        record=r0,
                        is_pre_anchor=False,
                        is_anchor=False,
                        calc_banked=r0.banked_gen,
                        calc_expired=None,
                    )
                )
                if r0.banked_gen > 0:
                    queue.append(
                        CreditTranche(
                            earned_idx=0,
                            earned_period=f"Unknown age (<= {r0.period_str})",
                            earned_start=r0.start_date,
                            earned_end=r0.end_date,
                            original_kwh=r0.banked_gen,
                            remaining_kwh=r0.banked_gen,
                        )
                    )
    else:
        for idx in range(anchor_idx):
            sim_rows.append(
                SimulationRow(
                    index=idx,
                    record=records[idx],
                    is_pre_anchor=True,
                    is_anchor=False,
                )
            )
        sim_rows.append(
            SimulationRow(
                index=anchor_idx,
                record=records[anchor_idx],
                is_pre_anchor=False,
                is_anchor=True,
                calc_banked=0.0,
                calc_expired=None,
            )
        )
        start_sim_idx = anchor_idx + 1

    verified_periods = 0
    expired_matches = 0
    banked_matches = 0
    total_cmp_expired = 0.0
    total_calc_expired = 0.0

    for idx in range(start_sim_idx, len(records)):
        rec = records[idx]
        net = rec.net_gen
        consumed = 0.0
        added = 0.0

        if net < 0:
            deficit = -net
            while deficit > 1e-6 and queue:
                tranche = queue[0]
                take = min(tranche.remaining_kwh, deficit)
                tranche.remaining_kwh -= take
                deficit -= take
                consumed += take
                if tranche.remaining_kwh <= 1e-6:
                    queue.popleft()
        elif net > 0:
            added = net
            queue.append(
                CreditTranche(
                    earned_idx=idx,
                    earned_period=rec.period_str,
                    earned_start=rec.start_date,
                    earned_end=rec.end_date,
                    original_kwh=net,
                    remaining_kwh=net,
                )
            )

        # Expire any credits that have reached 12 billing periods old at conclusion of cycle
        calc_expired = 0.0
        exp_breakdown: List[Tuple[str, float]] = []
        while queue and (idx - queue[0].earned_idx) >= 12:
            old_tranche = queue.popleft()
            calc_expired += old_tranche.remaining_kwh
            exp_breakdown.append((old_tranche.earned_period, old_tranche.remaining_kwh))

        calc_banked = sum(t.remaining_kwh for t in queue)

        exp_ok = nearly_equal(calc_expired, rec.cmp_expired)
        bank_ok = nearly_equal(calc_banked, rec.banked_gen)

        verified_periods += 1
        if exp_ok:
            expired_matches += 1
        if bank_ok:
            banked_matches += 1

        total_cmp_expired += rec.cmp_expired
        total_calc_expired += calc_expired

        sim_rows.append(
            SimulationRow(
                index=idx,
                record=rec,
                is_pre_anchor=False,
                is_anchor=False,
                consumed_from_bank=consumed,
                added_to_bank=added,
                calc_banked=calc_banked,
                calc_expired=calc_expired,
                expired_breakdown=exp_breakdown,
                bank_match=bank_ok,
                expired_match=exp_ok,
            )
        )

    return SimulationResult(
        rows=sim_rows,
        anchor_idx=anchor_idx,
        inferred_zero_before_first=inferred_zero_before_first,
        active_tranches=list(queue),
        verified_periods=verified_periods,
        expired_matches=expired_matches,
        banked_matches=banked_matches,
        total_cmp_expired=total_cmp_expired,
        total_calc_expired=total_calc_expired,
        all_expired_match=(verified_periods > 0 and expired_matches == verified_periods),
        all_banked_match=(verified_periods > 0 and banked_matches == verified_periods),
    )


def project_next_12_cycles(
    records: List[BillingPeriodRecord],
    active_tranches: List[CreditTranche],
    extra_monthly_usage_kwh: float = 0.0,
) -> List[ForecastStep]:
    """
    Project the next 12 billing periods using historical average net generation
    for each calendar month (adjusted by extra_monthly_usage_kwh).
    """
    if not records:
        return []

    by_month: Dict[int, List[float]] = defaultdict(list)
    all_nets: List[float] = []
    for rec in records:
        by_month[rec.end_date.month].append(rec.net_gen)
        all_nets.append(rec.net_gen)

    fallback_net = sum(all_nets) / len(all_nets) if all_nets else 0.0
    latest_idx = len(records) - 1
    latest_rec = records[-1]

    sim_queue: deque[CreditTranche] = deque(copy.deepcopy(active_tranches))
    steps: List[ForecastStep] = []

    for offset in range(1, 13):
        proj_idx = latest_idx + offset
        est_start = add_months(latest_rec.start_date, offset)
        est_end = add_months(latest_rec.end_date, offset)
        est_period_str = f"~{est_start.strftime('%m/%d/%Y')} - {est_end.strftime('%m/%d/%Y')}"

        hist_vals = by_month.get(est_end.month)
        base_net = (sum(hist_vals) / len(hist_vals)) if hist_vals else fallback_net
        # Extra usage reduces net generation (increases deficit drawn from bank)
        proj_net = base_net - extra_monthly_usage_kwh

        bank_change = 0.0
        if proj_net < 0:
            deficit = -proj_net
            drawn = 0.0
            while deficit > 1e-6 and sim_queue:
                t = sim_queue[0]
                take = min(t.remaining_kwh, deficit)
                t.remaining_kwh -= take
                deficit -= take
                drawn += take
                if t.remaining_kwh <= 1e-6:
                    sim_queue.popleft()
            bank_change = -drawn
        elif proj_net > 0:
            sim_queue.append(
                CreditTranche(
                    earned_idx=proj_idx,
                    earned_period=est_period_str,
                    earned_start=est_start,
                    earned_end=est_end,
                    original_kwh=proj_net,
                    remaining_kwh=proj_net,
                )
            )
            bank_change = proj_net

        expiring = 0.0
        exp_sources: List[Tuple[str, float]] = []
        while sim_queue and (proj_idx - sim_queue[0].earned_idx) >= 12:
            old = sim_queue.popleft()
            expiring += old.remaining_kwh
            exp_sources.append((old.earned_period, old.remaining_kwh))

        ending_bank = sum(t.remaining_kwh for t in sim_queue)
        steps.append(
            ForecastStep(
                cycle_offset=offset,
                est_start=est_start,
                est_end=est_end,
                est_period_str=est_period_str,
                est_net_kwh=proj_net,
                bank_change_kwh=bank_change,
                ending_bank_kwh=ending_bank,
                expiring_kwh=expiring,
                expiring_sources=exp_sources,
            )
        )

    return steps


# ---------------------------------------------------------------------------
# Qt GUI Components
# ---------------------------------------------------------------------------

class FolderSelectDialog(QDialog):
    """Startup dialog prompting for the PDF invoice folder (defaults to working directory)."""

    def __init__(self, default_folder: Path, parent: Optional[QWidget] = None) -> None:
        super().__init__(parent)
        self.setWindowTitle("CMP NEB Credit Tracker — Select Invoice Folder")
        self.setMinimumWidth(620)

        layout = QVBoxLayout(self)
        layout.setSpacing(12)

        intro = QLabel(
            "Select the folder containing your Central Maine Power (CMP) PDF invoices.\n"
            "The program will extract 'Your Generation Details' from every PDF, combine and\n"
            "deduplicate overlapping billing periods, check for gaps, and verify CMP's calculations."
        )
        intro.setWordWrap(True)
        layout.addWidget(intro)

        path_row = QHBoxLayout()
        self.path_edit = QLineEdit(str(default_folder))
        self.path_edit.setPlaceholderText("Path to folder containing CMP PDF invoices...")
        browse_btn = QPushButton("Browse...")
        browse_btn.clicked.connect(self._browse)
        path_row.addWidget(self.path_edit, stretch=1)
        path_row.addWidget(browse_btn)
        layout.addLayout(path_row)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        ok_btn = buttons.button(QDialogButtonBox.StandardButton.Ok)
        if ok_btn is not None:
            ok_btn.setText("Load & Analyze PDFs")
        buttons.accepted.connect(self._validate_and_accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

    def _browse(self) -> None:
        start_dir = self.path_edit.text().strip() or str(Path.cwd())
        selected = QFileDialog.getExistingDirectory(
            self,
            "Select Folder Containing CMP PDF Invoices",
            start_dir,
        )
        if selected:
            self.path_edit.setText(selected)

    def _validate_and_accept(self) -> None:
        folder = Path(self.path_edit.text().strip())
        if not folder.exists() or not folder.is_dir():
            QMessageBox.warning(
                self,
                "Invalid Folder",
                f"The specified path does not exist or is not a folder:\n{folder}",
            )
            return
        self.accept()

    def selected_folder(self) -> Path:
        return Path(self.path_edit.text().strip())


class KpiCard(QFrame):
    """Compact metric card for the summary bar."""

    def __init__(self, title: str, value: str = "—", subtitle: str = "") -> None:
        super().__init__()
        self.setFrameShape(QFrame.Shape.StyledPanel)
        self.setStyleSheet(
            "QFrame { background-color: #f8fafc; border: 1px solid #cbd5e1; border-radius: 6px; }"
        )
        layout = QVBoxLayout(self)
        layout.setContentsMargins(12, 8, 12, 8)
        layout.setSpacing(2)

        self.title_lbl = QLabel(title)
        self.title_lbl.setStyleSheet("border: none; color: #475569; font-size: 11px; font-weight: 600;")
        self.val_lbl = QLabel(value)
        self.val_lbl.setStyleSheet("border: none; color: #0f172a; font-size: 18px; font-weight: 700;")
        self.sub_lbl = QLabel(subtitle)
        self.sub_lbl.setStyleSheet("border: none; color: #64748b; font-size: 11px;")

        layout.addWidget(self.title_lbl)
        layout.addWidget(self.val_lbl)
        layout.addWidget(self.sub_lbl)

    def set_data(self, value: str, subtitle: str = "", value_color: str = "#0f172a") -> None:
        self.val_lbl.setText(value)
        self.val_lbl.setStyleSheet(
            f"border: none; color: {value_color}; font-size: 18px; font-weight: 700;"
        )
        self.sub_lbl.setText(subtitle)


class NebCreditsWindow(QMainWindow):
    def __init__(self) -> None:
        super().__init__()
        self.setWindowTitle("CMP Net Energy Billing (NEB) — FIFO Credit Expiration Tracker")
        self.resize(1360, 860)

        self.current_folder: Path = Path.cwd()
        self.parse_results: List[PdfParseResult] = []
        self.records: List[BillingPeriodRecord] = []
        self.sim_result: Optional[SimulationResult] = None
        self.duplicates_merged: int = 0
        self.merge_notes: List[str] = []

        self._build_ui()

    def _build_ui(self) -> None:
        central = QWidget()
        self.setCentralWidget(central)
        root = QVBoxLayout(central)
        root.setContentsMargins(12, 12, 12, 12)
        root.setSpacing(10)

        # --- Top Bar ---
        top_bar = QHBoxLayout()
        self.folder_lbl = QLabel("Folder: —")
        self.folder_lbl.setStyleSheet("font-weight: 600; color: #1e293b;")
        change_btn = QPushButton("Change Folder...")
        change_btn.clicked.connect(self._on_change_folder)
        reload_btn = QPushButton("Reload")
        reload_btn.clicked.connect(self._on_reload)
        export_btn = QPushButton("Export History CSV...")
        export_btn.clicked.connect(self._on_export_csv)

        top_bar.addWidget(self.folder_lbl, stretch=1)
        top_bar.addWidget(change_btn)
        top_bar.addWidget(reload_btn)
        top_bar.addWidget(export_btn)
        root.addLayout(top_bar)

        # --- Verification Confirmation Banner ---
        self.verify_banner = QLabel("")
        self.verify_banner.setWordWrap(True)
        self.verify_banner.setContentsMargins(12, 10, 12, 10)
        root.addWidget(self.verify_banner)

        # --- KPI Summary Cards ---
        kpi_row = QHBoxLayout()
        kpi_row.setSpacing(10)
        self.card_bank = KpiCard("Current Banked Credits")
        self.card_soon = KpiCard("Expiring Within 3 Cycles")
        self.card_next = KpiCard("Next Credit Expiration")
        self.card_expired = KpiCard("Historical Expired (CMP vs Calc)")
        self.card_coverage = KpiCard("Invoices & Billing Periods")

        for card in (
            self.card_bank,
            self.card_soon,
            self.card_next,
            self.card_expired,
            self.card_coverage,
        ):
            kpi_row.addWidget(card, stretch=1)
        root.addLayout(kpi_row)

        # --- Main Tabs ---
        self.tabs = QTabWidget()
        root.addWidget(self.tabs, stretch=1)

        # Tab 1: Active Tranches & 12-Month Expiration Forecast
        tab1 = QWidget()
        t1_layout = QVBoxLayout(tab1)
        t1_layout.setSpacing(8)

        splitter = QSplitter(Qt.Orientation.Vertical)
        t1_layout.addWidget(splitter)

        # Upper pane: Active Banked Tranches
        tranche_panel = QWidget()
        tp_layout = QVBoxLayout(tranche_panel)
        tp_layout.setContentsMargins(0, 0, 0, 0)
        tp_header = QLabel(
            "Active Banked Credit Tranches (FIFO Order — Oldest Expiring First)"
        )
        tp_header.setStyleSheet("font-size: 13px; font-weight: 700; color: #0f172a;")
        tp_layout.addWidget(tp_header)

        self.tranche_table = QTableWidget()
        self._configure_table(
            self.tranche_table,
            [
                "Earned Billing Period",
                "Original Surplus (kWh)",
                "Remaining (kWh)",
                "Age (Cycles)",
                "Cycles Left",
                "Est. Expiration Period",
                "Cumulative Net Draw Needed (kWh)",
                "Avg Net Draw Needed / Cycle",
                "Risk Status",
            ],
        )
        tp_layout.addWidget(self.tranche_table)
        splitter.addWidget(tranche_panel)

        # Lower pane: 12-Month Projection Simulator
        sim_panel = QWidget()
        sp_layout = QVBoxLayout(sim_panel)
        sp_layout.setContentsMargins(0, 4, 0, 0)

        sim_controls = QHBoxLayout()
        sim_title = QLabel("12-Cycle Forward Projection (Based on Your Historical Monthly Net Usage)")
        sim_title.setStyleSheet("font-size: 13px; font-weight: 700; color: #0f172a;")
        sim_controls.addWidget(sim_title, stretch=1)

        sim_controls.addWidget(QLabel("Extra Monthly Usage Adjustment:"))
        self.usage_adj_spin = QSpinBox()
        self.usage_adj_spin.setRange(-2000, 5000)
        self.usage_adj_spin.setSingleStep(50)
        self.usage_adj_spin.setSuffix(" kWh/mo")
        self.usage_adj_spin.setToolTip(
            "Positive values simulate higher monthly usage (burning credits faster).\n"
            "Negative values simulate lower usage or more solar generation."
        )
        self.usage_adj_spin.valueChanged.connect(self._refresh_forecast_table)
        sim_controls.addWidget(self.usage_adj_spin)
        sp_layout.addLayout(sim_controls)

        self.forecast_summary_lbl = QLabel("")
        self.forecast_summary_lbl.setStyleSheet("font-weight: 600; color: #334155;")
        sp_layout.addWidget(self.forecast_summary_lbl)

        self.forecast_table = QTableWidget()
        self._configure_table(
            self.forecast_table,
            [
                "Cycle +N",
                "Estimated Billing Period",
                "Projected Net (Gen - Use)",
                "Bank Draw / Add (kWh)",
                "Projected Ending Bank (kWh)",
                "Projected Expiring (kWh)",
                "Expiring Tranche Source(s)",
            ],
        )
        sp_layout.addWidget(self.forecast_table)
        splitter.addWidget(sim_panel)
        splitter.setStretchFactor(0, 5)
        splitter.setStretchFactor(1, 5)

        self.tabs.addTab(tab1, "Expiration Forecast & Active Tranches")

        # Tab 2: Complete History & CMP Verification
        tab2 = QWidget()
        t2_layout = QVBoxLayout(tab2)
        self.history_table = QTableWidget()
        self._configure_table(
            self.history_table,
            [
                "Billing Period",
                "Usage",
                "Self-Gen",
                "Alloc-Gen",
                "Net (Gen-Use)",
                "CMP Banked",
                "Calc Banked",
                "Bank Diff",
                "CMP Expired",
                "Calc Expired",
                "Exp Diff",
                "Status",
                "Source PDF",
            ],
        )
        t2_layout.addWidget(self.history_table)
        self.tabs.addTab(tab2, "Billing History & CMP Verification")

        # Tab 3: PDF Diagnostics & Raw Extracted Text
        tab3 = QWidget()
        t3_layout = QVBoxLayout(tab3)
        diag_splitter = QSplitter(Qt.Orientation.Vertical)
        t3_layout.addWidget(diag_splitter)

        self.pdf_table = QTableWidget()
        self._configure_table(
            self.pdf_table,
            ["PDF File", "Page", "Rows Extracted", "Allocated Col?", "Date Range", "Notes / Errors"],
        )
        self.pdf_table.itemSelectionChanged.connect(self._on_pdf_selected)
        diag_splitter.addWidget(self.pdf_table)

        raw_box = QWidget()
        rb_layout = QVBoxLayout(raw_box)
        rb_layout.setContentsMargins(0, 4, 0, 0)
        rb_layout.addWidget(QLabel("Merge Log & Selected PDF Raw Section Text:"))
        self.log_text = QPlainTextEdit()
        self.log_text.setReadOnly(True)
        self.log_text.setFont(QFont("Consolas", 9))
        rb_layout.addWidget(self.log_text)
        diag_splitter.addWidget(raw_box)
        diag_splitter.setStretchFactor(0, 4)
        diag_splitter.setStretchFactor(1, 6)

        self.tabs.addTab(tab3, "Loaded PDFs & Parser Log")

    @staticmethod
    def _configure_table(table: QTableWidget, headers: List[str]) -> None:
        table.setColumnCount(len(headers))
        table.setHorizontalHeaderLabels(headers)
        table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        table.setAlternatingRowColors(True)
        table.verticalHeader().setVisible(False)
        hdr = table.horizontalHeader()
        hdr.setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        hdr.setStretchLastSection(True)

    # -----------------------------------------------------------------------
    # Core Loading Pipeline
    # -----------------------------------------------------------------------

    def load_folder(self, folder: Path, terminate_on_gap: bool = True) -> bool:
        """
        Load all PDFs from folder, deduplicate, check gaps (terminating if found),
        check zero-bank anchor, run FIFO simulation, and populate GUI.
        """
        self.current_folder = folder
        self.folder_lbl.setText(f"Folder: {folder}")

        pdf_files = sorted(folder.glob("*.pdf"))
        if not pdf_files:
            QMessageBox.warning(
                self,
                "No PDF Files Found",
                f"No .pdf files were found in:\n{folder}\n\n"
                "Please place your CMP PDF invoices in this folder or browse to another folder.",
            )
            return False

        self.parse_results = [parse_cmp_pdf(p) for p in pdf_files]
        self.records, self.duplicates_merged, self.merge_notes = combine_and_deduplicate(
            self.parse_results
        )

        if not self.records:
            errors = "\n".join(
                f"• {r.file_path.name}: {r.error or 'No rows extracted'}"
                for r in self.parse_results
            )
            QMessageBox.critical(
                self,
                "Could Not Extract CMP Table",
                "Failed to extract 'Your Generation Details' from any PDF in the selected folder.\n\n"
                f"Details:\n{errors}",
            )
            return False

        # --- Gap Detection (Mandatory Termination Requirement) ---
        gaps = detect_billing_gaps(self.records)
        if gaps:
            gap_lines = []
            for g in gaps:
                gap_lines.append(
                    f"• Missing ~{g.approx_missing_periods} billing period(s) "
                    f"({g.missing_start.strftime('%m/%d/%Y')} to {g.missing_end.strftime('%m/%d/%Y')}, "
                    f"{g.gap_days} days)\n"
                    f"   Between: {g.prev_record.period_str}  and  {g.next_record.period_str}"
                )
            QMessageBox.critical(
                self,
                "Missing Billing Periods Detected — Program Terminating",
                "One or more gaps were found in the combined CMP billing periods:\n\n"
                + "\n\n".join(gap_lines)
                + "\n\nContinuous billing history is required for accurate FIFO credit expiration "
                "tracking. Please add the missing CMP invoice(s) to the folder and run again.\n\n"
                "The program will now terminate.",
            )
            if terminate_on_gap:
                QApplication.quit()
                sys.exit(1)
            return False

        # --- Run FIFO Simulation ---
        self.sim_result = run_fifo_simulation(self.records)

        # --- Warn if NO Zero-Bank Billing Period Exists ---
        if self.sim_result.anchor_idx is None:
            extra_note = ""
            if self.sim_result.inferred_zero_before_first:
                extra_note = (
                    "\n\nNote: The oldest billing period's math suggests the prior month may have "
                    "ended at 0 banked kWh, so calculations were started there — however, adding "
                    "an older invoice that explicitly shows 0 Banked Generation is still recommended."
                )
            QMessageBox.warning(
                self,
                "No Zero-Credit Billing Period Found",
                "None of the loaded CMP billing periods have 0 Banked Generation.\n\n"
                "Without a zero-bank starting period, the ages of your earliest banked kWh "
                "credits cannot be determined with certainty, which can affect expiration "
                "predictions and CMP verification.\n\n"
                "Please locate and add an older CMP invoice that includes a billing period "
                "with 0 Banked Generation." + extra_note,
            )

        self._populate_all_views()
        return True

    # -----------------------------------------------------------------------
    # UI Population
    # -----------------------------------------------------------------------

    def _populate_all_views(self) -> None:
        assert self.sim_result is not None
        sim = self.sim_result

        # 1. Verification Confirmation Banner
        if sim.anchor_idx is None and not sim.inferred_zero_before_first:
            self.verify_banner.setText(
                "WARNING — No Zero-Bank Anchor Period Found: Oldest loaded invoice already had a "
                f"non-zero bank ({fmt_kwh(self.records[0].banked_gen)} kWh). Add an older CMP "
                "invoice showing 0 Banked Generation for exact FIFO vintage tracking. "
                f"(Current comparison: Expired matches {sim.expired_matches}/{sim.verified_periods}, "
                f"Banked matches {sim.banked_matches}/{sim.verified_periods}.)"
            )
            self.verify_banner.setStyleSheet(
                "background-color: #fef3c7; color: #92400e; border: 1px solid #f59e0b; "
                "border-radius: 6px; font-weight: 600;"
            )
        elif sim.all_expired_match and sim.all_banked_match:
            anchor_label = (
                self.records[sim.anchor_idx].period_str
                if sim.anchor_idx is not None
                else f"Inferred before {self.records[0].period_str}"
            )
            self.verify_banner.setText(
                f"CMP VERIFICATION CONFIRMED: Independent FIFO calculation matches CMP's reported "
                f"Unused Expired Credits AND Banked Generation across all {sim.verified_periods}/"
                f"{sim.verified_periods} billing periods since zero-bank anchor ({anchor_label}). "
                f"Total Unused Expired Credits: CMP = {fmt_kwh(sim.total_cmp_expired)} kWh | "
                f"Calculated = {fmt_kwh(sim.total_calc_expired)} kWh."
            )
            self.verify_banner.setStyleSheet(
                "background-color: #dcfce7; color: #166534; border: 1px solid #22c55e; "
                "border-radius: 6px; font-weight: 600;"
            )
        else:
            self.verify_banner.setText(
                f"VERIFICATION MISMATCH DETECTED: Independent FIFO calculation matched CMP's "
                f"Unused Expired Credits on {sim.expired_matches}/{sim.verified_periods} periods "
                f"(Total CMP = {fmt_kwh(sim.total_cmp_expired)} kWh vs Calc = "
                f"{fmt_kwh(sim.total_calc_expired)} kWh) and Banked Generation on "
                f"{sim.banked_matches}/{sim.verified_periods} periods. Inspect red-highlighted "
                "rows in the 'Billing History & CMP Verification' tab."
            )
            self.verify_banner.setStyleSheet(
                "background-color: #fee2e2; color: #991b1b; border: 1px solid #ef4444; "
                "border-radius: 6px; font-weight: 600;"
            )

        # 2. KPI Cards
        latest_idx = len(self.records) - 1
        latest_rec = self.records[-1]
        current_bank = sum(t.remaining_kwh for t in sim.active_tranches)

        expiring_3 = sum(
            t.remaining_kwh
            for t in sim.active_tranches
            if (12 - (latest_idx - t.earned_idx)) <= 3
        )

        self.card_bank.set_data(
            f"{fmt_kwh(current_bank)} kWh",
            f"As of {latest_rec.end_date.strftime('%m/%d/%Y')} (CMP: {fmt_kwh(latest_rec.banked_gen)} kWh)",
            "#0f172a",
        )
        self.card_soon.set_data(
            f"{fmt_kwh(expiring_3)} kWh",
            "Remaining credits with <= 3 billing cycles left",
            "#dc2626" if expiring_3 > 0 else "#15803d",
        )

        if sim.active_tranches:
            oldest = sim.active_tranches[0]
            cycles_left = 12 - (latest_idx - oldest.earned_idx)
            est_exp_end = add_months(oldest.earned_end, 12)
            self.card_next.set_data(
                f"{fmt_kwh(oldest.remaining_kwh)} kWh",
                f"In {cycles_left} cycle(s) (~{est_exp_end.strftime('%b %Y')})",
                "#dc2626" if cycles_left <= 2 else ("#d97706" if cycles_left <= 4 else "#0f172a"),
            )
        else:
            self.card_next.set_data("0 kWh", "Bank is currently empty", "#15803d")

        exp_color = "#15803d" if sim.all_expired_match else "#dc2626"
        self.card_expired.set_data(
            f"{fmt_kwh(sim.total_cmp_expired)} / {fmt_kwh(sim.total_calc_expired)} kWh",
            f"{sim.expired_matches}/{sim.verified_periods} periods verified",
            exp_color,
        )

        loaded_pdfs = sum(1 for r in self.parse_results if r.records)
        self.card_coverage.set_data(
            f"{len(self.records)} Periods",
            f"{loaded_pdfs} PDF(s) loaded, {self.duplicates_merged} overlap(s) merged",
            "#0f172a",
        )

        # 3. Populate Tables
        self._populate_tranche_table()
        self._refresh_forecast_table()
        self._populate_history_table()
        self._populate_pdf_diagnostics()

    def _populate_tranche_table(self) -> None:
        assert self.sim_result is not None
        tranches = self.sim_result.active_tranches
        latest_idx = len(self.records) - 1

        self.tranche_table.setRowCount(len(tranches))
        cum_kwh = 0.0

        for r_idx, t in enumerate(tranches):
            age = latest_idx - t.earned_idx
            cycles_left = max(1, 12 - age)
            est_exp_start = add_months(t.earned_start, 12)
            est_exp_end = add_months(t.earned_end, 12)
            est_exp_str = f"~{est_exp_start.strftime('%m/%d/%Y')} - {est_exp_end.strftime('%m/%d/%Y')}"

            cum_kwh += t.remaining_kwh
            avg_needed_per_cycle = cum_kwh / cycles_left

            if cycles_left <= 2:
                status_text = "CRITICAL — Expiring Soon"
                bg = QColor("#fee2e2")
                fg = QColor("#991b1b")
            elif cycles_left <= 4:
                status_text = "WARNING — Watch Closely"
                bg = QColor("#fef3c7")
                fg = QColor("#92400e")
            else:
                status_text = "OK"
                bg = None
                fg = QColor("#166534")

            row_vals = [
                t.earned_period,
                fmt_kwh(t.original_kwh),
                fmt_kwh(t.remaining_kwh),
                f"{age} / 12",
                str(cycles_left),
                est_exp_str,
                fmt_kwh(cum_kwh),
                f"{fmt_kwh(avg_needed_per_cycle)} kWh/cycle",
                status_text,
            ]
            for c_idx, text in enumerate(row_vals):
                item = QTableWidgetItem(text)
                if c_idx in (1, 2, 3, 4, 6, 7):
                    item.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                if bg is not None:
                    item.setBackground(bg)
                if c_idx == 8:
                    item.setForeground(fg)
                    f = item.font()
                    f.setBold(True)
                    item.setFont(f)
                self.tranche_table.setItem(r_idx, c_idx, item)

    def _refresh_forecast_table(self) -> None:
        if not self.sim_result or not self.records:
            return
        adj = float(self.usage_adj_spin.value())
        steps = project_next_12_cycles(self.records, self.sim_result.active_tranches, adj)

        total_proj_exp = sum(s.expiring_kwh for s in steps)
        first_exp = next((s for s in steps if s.expiring_kwh > 1e-6), None)

        if total_proj_exp > 1e-6 and first_exp is not None:
            self.forecast_summary_lbl.setText(
                f"Projected Expirations (next 12 cycles): {fmt_kwh(total_proj_exp)} kWh at risk — "
                f"first expiration of {fmt_kwh(first_exp.expiring_kwh)} kWh projected in "
                f"Cycle +{first_exp.cycle_offset} ({first_exp.est_period_str})."
            )
            self.forecast_summary_lbl.setStyleSheet("font-weight: 700; color: #b91c1c;")
        else:
            self.forecast_summary_lbl.setText(
                "Projected Expirations (next 12 cycles): 0 kWh — your typical monthly usage "
                "(plus adjustment) is projected to consume all currently banked credits in time."
            )
            self.forecast_summary_lbl.setStyleSheet("font-weight: 700; color: #15803d;")

        self.forecast_table.setRowCount(len(steps))
        for r_idx, s in enumerate(steps):
            src_str = ", ".join(f"{p} ({fmt_kwh(k)} kWh)" for p, k in s.expiring_sources) or "—"
            vals = [
                f"+{s.cycle_offset}",
                s.est_period_str,
                fmt_signed_kwh(s.est_net_kwh),
                fmt_signed_kwh(s.bank_change_kwh),
                fmt_kwh(s.ending_bank_kwh),
                fmt_kwh(s.expiring_kwh),
                src_str,
            ]
            for c_idx, text in enumerate(vals):
                item = QTableWidgetItem(text)
                if c_idx in (0, 2, 3, 4, 5):
                    item.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                if s.expiring_kwh > 1e-6:
                    item.setBackground(QColor("#fee2e2"))
                    if c_idx == 5:
                        item.setForeground(QColor("#991b1b"))
                        f = item.font()
                        f.setBold(True)
                        item.setFont(f)
                self.forecast_table.setItem(r_idx, c_idx, item)

    def _populate_history_table(self) -> None:
        assert self.sim_result is not None
        rows = self.sim_result.rows
        self.history_table.setRowCount(len(rows))

        for r_idx, sr in enumerate(rows):
            rec = sr.record
            bank_diff = (sr.calc_banked - rec.banked_gen) if sr.calc_banked is not None else None
            exp_diff = (sr.calc_expired - rec.cmp_expired) if sr.calc_expired is not None else None

            if sr.is_pre_anchor:
                status = "Pre-anchor"
                row_bg = QColor("#f1f5f9")
                status_fg = QColor("#64748b")
            elif sr.is_anchor:
                status = "ZERO-BANK ANCHOR"
                row_bg = QColor("#dbeafe")
                status_fg = QColor("#1d4ed8")
            elif sr.bank_match and sr.expired_match:
                status = "OK — Verified"
                row_bg = None
                status_fg = QColor("#15803d")
            elif sr.calc_expired is None:
                status = "Unanchored Start"
                row_bg = QColor("#fef3c7")
                status_fg = QColor("#92400e")
            else:
                status = "MISMATCH"
                row_bg = QColor("#fee2e2")
                status_fg = QColor("#991b1b")

            vals = [
                rec.period_str,
                fmt_kwh(rec.usage),
                fmt_kwh(rec.self_gen),
                fmt_kwh(rec.allocated_gen),
                fmt_signed_kwh(rec.net_gen),
                fmt_kwh(rec.banked_gen),
                fmt_kwh(sr.calc_banked),
                fmt_signed_kwh(bank_diff) if bank_diff is not None else "—",
                fmt_kwh(rec.cmp_expired),
                fmt_kwh(sr.calc_expired),
                fmt_signed_kwh(exp_diff) if exp_diff is not None else "—",
                status,
                rec.source_file,
            ]

            for c_idx, text in enumerate(vals):
                item = QTableWidgetItem(text)
                if c_idx in range(1, 11):
                    item.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                if row_bg is not None:
                    item.setBackground(row_bg)
                if c_idx == 11:
                    item.setForeground(status_fg)
                    f = item.font()
                    f.setBold(True)
                    item.setFont(f)
                self.history_table.setItem(r_idx, c_idx, item)

    def _populate_pdf_diagnostics(self) -> None:
        self.pdf_table.setRowCount(len(self.parse_results))
        for r_idx, pr in enumerate(self.parse_results):
            if pr.records:
                min_d = min(r.start_date for r in pr.records)
                max_d = max(r.end_date for r in pr.records)
                drange = f"{min_d.strftime('%m/%d/%Y')} to {max_d.strftime('%m/%d/%Y')}"
            else:
                drange = "—"

            notes_parts = []
            if pr.error:
                notes_parts.append(f"ERROR: {pr.error}")
            notes_parts.extend(pr.warnings)
            notes = "; ".join(notes_parts) or "Parsed cleanly"

            vals = [
                pr.file_path.name,
                str(pr.page_number) if pr.page_number else "—",
                str(len(pr.records)),
                "Yes" if pr.has_allocated_col else "No (set to 0)",
                drange,
                notes,
            ]
            for c_idx, text in enumerate(vals):
                item = QTableWidgetItem(text)
                if c_idx in (1, 2):
                    item.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                if pr.error:
                    item.setBackground(QColor("#fee2e2"))
                self.pdf_table.setItem(r_idx, c_idx, item)

        self._render_log_text(selected_pdf_idx=None)

    def _on_pdf_selected(self) -> None:
        selected = self.pdf_table.selectedItems()
        if not selected:
            return
        self._render_log_text(selected_pdf_idx=selected[0].row())

    def _render_log_text(self, selected_pdf_idx: Optional[int]) -> None:
        lines: List[str] = [
            f"Folder: {self.current_folder}",
            f"Unique billing periods: {len(self.records)} | Duplicate overlaps merged: {self.duplicates_merged}",
        ]
        if self.merge_notes:
            lines.append("\n--- Overlap / Revision Notes ---")
            lines.extend(self.merge_notes)

        if selected_pdf_idx is not None and 0 <= selected_pdf_idx < len(self.parse_results):
            pr = self.parse_results[selected_pdf_idx]
            lines.append(f"\n--- Raw Section Text from {pr.file_path.name} (Page {pr.page_number}) ---")
            lines.append(pr.raw_section_text or "(No section text extracted)")
        else:
            lines.append("\n(Click any PDF row above to inspect its raw extracted section text.)")

        self.log_text.setPlainText("\n".join(lines))

    # -----------------------------------------------------------------------
    # Actions
    # -----------------------------------------------------------------------

    def _on_change_folder(self) -> None:
        dlg = FolderSelectDialog(self.current_folder, self)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            self.load_folder(dlg.selected_folder(), terminate_on_gap=True)

    def _on_reload(self) -> None:
        self.load_folder(self.current_folder, terminate_on_gap=True)

    def _on_export_csv(self) -> None:
        if not self.sim_result:
            return
        default_out = self.current_folder / "cmp_neb_verification.csv"
        out_path, _ = QFileDialog.getSaveFileName(
            self,
            "Export Billing History & Verification CSV",
            str(default_out),
            "CSV Files (*.csv)",
        )
        if not out_path:
            return
        with open(out_path, "w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow([
                "Start Date",
                "End Date",
                "Billing Period",
                "Usage (kWh)",
                "Self-Generation (kWh)",
                "Allocated Generation (kWh)",
                "Net Gen (kWh)",
                "CMP Banked (kWh)",
                "Calc Banked (kWh)",
                "CMP Expired (kWh)",
                "Calc Expired (kWh)",
                "Expired Match",
                "Banked Match",
                "Source PDF",
            ])
            for sr in self.sim_result.rows:
                r = sr.record
                writer.writerow([
                    r.start_date.isoformat(),
                    r.end_date.isoformat(),
                    r.period_str,
                    r.usage,
                    r.self_gen,
                    r.allocated_gen,
                    r.net_gen,
                    r.banked_gen,
                    "" if sr.calc_banked is None else sr.calc_banked,
                    r.cmp_expired,
                    "" if sr.calc_expired is None else sr.calc_expired,
                    "" if sr.expired_match is None else sr.expired_match,
                    "" if sr.bank_match is None else sr.bank_match,
                    r.source_file,
                ])
        QMessageBox.information(self, "Export Complete", f"Saved CSV to:\n{out_path}")


# ---------------------------------------------------------------------------
# Entry Point
# ---------------------------------------------------------------------------

def main() -> int:
    app = QApplication(sys.argv)
    app.setStyle("Fusion")

    default_dir = Path.cwd()
    dlg = FolderSelectDialog(default_dir)
    if dlg.exec() != QDialog.DialogCode.Accepted:
        return 0

    window = NebCreditsWindow()
    loaded = window.load_folder(dlg.selected_folder(), terminate_on_gap=True)
    if not loaded:
        return 1

    window.show()
    return app.exec()


if __name__ == "__main__":
    sys.exit(main())
