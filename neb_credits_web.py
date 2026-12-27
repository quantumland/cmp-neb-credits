"""
CMP Net Energy Billing (NEB) Credit Expiration Tracker — Chrome (Streamlit) Edition
-----------------------------------------------------------------------------------
Keeps the exact same pdfplumber parser, deduplication, gap detection, zero-bank
anchor verification, 12-cycle FIFO engine, and forward projection as neb_credits.py,
rendered in Google Chrome instead of Qt.

Run locally in your uv environment:
    cd C:\\Users\\johni\\Python_UV_VENVs\\NEB_Credits
    uv run streamlit run .\\neb_credits_web.py
"""

from __future__ import annotations

import calendar
import copy
import csv
import io
import itertools
import re
from collections import defaultdict, deque
from dataclasses import dataclass, field
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Dict, List, Optional, Tuple, Union

import pandas as pd
import pdfplumber
import streamlit as st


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
    file_name: str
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
NUMERIC_TOKEN_RE = re.compile(
    r"^\(?[+-]?\d{1,3}(?:,\d{3})*(?:\.\d+)?\)?$|^\(?[+-]?\d+(?:\.\d+)?\)?$"
)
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
    for w in line:
        m = DATE_RANGE_RE.search(w["text"])
        if m:
            s_dt = parse_date_str(m.group(1))
            e_dt = parse_date_str(m.group(2))
            return s_dt, e_dt, f"{s_dt.strftime('%m/%d/%Y')} - {e_dt.strftime('%m/%d/%Y')}", float(w["x1"])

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


def parse_cmp_pdf(source: Union[Path, io.BytesIO], file_name: str) -> PdfParseResult:
    """Locate and parse 'Your Generation Details' from a CMP PDF path or BytesIO stream."""
    res = PdfParseResult(file_name=file_name)

    try:
        with pdfplumber.open(source) as pdf:
            for page_idx, page in enumerate(pdf.pages, start=1):
                words = page.extract_words(
                    keep_blank_chars=False,
                    use_text_flow=False,
                    extra_attrs=[],
                )
                lines = _group_words_into_lines(words, y_tolerance=3.5)

                section_idx: Optional[int] = None
                for i, line in enumerate(lines):
                    if "your generation details" in _line_text(line).lower():
                        section_idx = i
                        break

                if section_idx is None:
                    continue

                res.page_number = page_idx
                preview_end = min(len(lines), section_idx + 28)
                res.raw_section_text = "\n".join(_line_text(l) for l in lines[section_idx:preview_end])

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
                has_allocated = "allocated_gen" in col_spans
                res.has_allocated_col = has_allocated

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
                    ordered_cols = [(c, float(idx * 100)) for idx, c in enumerate(canonical_order)]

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
                            source_file=file_name,
                            has_allocated_col=has_allocated,
                        )
                    )

                if res.records:
                    break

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
    anchor_idx: Optional[int] = None
    for idx, rec in enumerate(records):
        if nearly_equal(rec.banked_gen, 0.0):
            anchor_idx = idx
            break

    inferred_zero_before_first = False
    if anchor_idx is None and records:
        r0 = records[0]
        implied_prev_bank = r0.banked_gen + r0.cmp_expired - r0.net_gen
        if nearly_equal(implied_prev_bank, 0.0):
            inferred_zero_before_first = True

    sim_rows: List[SimulationRow] = []
    queue: deque[CreditTranche] = deque()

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
                SimulationRow(index=idx, record=records[idx], is_pre_anchor=True, is_anchor=False)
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


def build_csv_bytes(sim: SimulationResult) -> bytes:
    buf = io.StringIO()
    writer = csv.writer(buf)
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
    for sr in sim.rows:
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
    return buf.getvalue().encode("utf-8")


# ---------------------------------------------------------------------------
# Streamlit Chrome UI
# ---------------------------------------------------------------------------

def main() -> None:
    icon_file = Path(__file__).parent / "neb_credits.png"
    st.set_page_config(
        page_title="CMP NEB Credit Expiration Tracker",
        page_icon=str(icon_file) if icon_file.exists() else "☀️",
        layout="wide",
    )

    st.title("CMP Net Energy Billing (NEB) — FIFO Credit Expiration Tracker")

    # --- Sidebar: PDF Input Options ---
    with st.sidebar:
        st.header("Load CMP PDF Invoices")
        input_mode = st.radio(
            "Input Method",
            options=[
                "Select Folder (Chrome)",
                "Select / Drag PDF Files",
                "Local Folder Path",
            ],
            index=0,
            help="Use 'Select Folder' or 'Select PDF Files' in Chrome on any OS, "
                 "or 'Local Folder Path' when running locally on your own PC.",
        )

        parse_results: List[PdfParseResult] = []
        source_label = ""

        if input_mode == "Select Folder (Chrome)":
            uploaded_files = st.file_uploader(
                "Choose your CMP invoices folder",
                type=["pdf"],
                accept_multiple_files="directory",
            )
            if uploaded_files:
                source_label = f"Uploaded folder ({len(uploaded_files)} PDF file(s))"
                for uf in sorted(uploaded_files, key=lambda f: f.name):
                    parse_results.append(
                        parse_cmp_pdf(io.BytesIO(uf.getvalue()), Path(uf.name).name)
                    )

        elif input_mode == "Select / Drag PDF Files":
            uploaded_files = st.file_uploader(
                "Choose or drag-and-drop CMP PDF invoices",
                type=["pdf"],
                accept_multiple_files=True,
            )
            if uploaded_files:
                source_label = f"Uploaded files ({len(uploaded_files)} PDF file(s))"
                for uf in sorted(uploaded_files, key=lambda f: f.name):
                    parse_results.append(
                        parse_cmp_pdf(io.BytesIO(uf.getvalue()), Path(uf.name).name)
                    )

        else:
            folder_str = st.text_input(
                "Local folder path containing CMP PDFs",
                value=str(Path.cwd()),
            )
            folder_path = Path(folder_str.strip()) if folder_str.strip() else Path.cwd()
            if not folder_path.exists() or not folder_path.is_dir():
                st.error(f"Folder does not exist:\n{folder_path}")
                st.stop()
            pdf_files = sorted(folder_path.glob("*.pdf"))
            source_label = str(folder_path)
            if not pdf_files:
                st.warning(f"No .pdf files found in:\n{folder_path}")
            else:
                for p in pdf_files:
                    parse_results.append(parse_cmp_pdf(p, p.name))

    if not parse_results:
        st.info(
            "Select your CMP PDF invoice folder or drag your PDFs into the sidebar on the left "
            "to analyze your 12-month FIFO net metering credits."
        )
        return

    records, duplicates_merged, merge_notes = combine_and_deduplicate(parse_results)

    if not records:
        st.error("Could not extract 'Your Generation Details' from any of the loaded PDFs.")
        for pr in parse_results:
            st.write(f"- **{pr.file_name}**: {pr.error or 'No rows extracted'}")
        st.stop()

    # --- Gap Detection (Warn & Halt Processing) ---
    gaps = detect_billing_gaps(records)
    if gaps:
        gap_md = "\n".join(
            f"- **Missing ~{g.approx_missing_periods} billing period(s)** "
            f"(`{g.missing_start.strftime('%m/%d/%Y')}` to `{g.missing_end.strftime('%m/%d/%Y')}`, "
            f"{g.gap_days} days) between `{g.prev_record.period_str}` and `{g.next_record.period_str}`"
            for g in gaps
        )
        st.error(
            "### Missing Billing Periods Detected — Analysis Halted\n\n"
            f"{gap_md}\n\n"
            "Continuous billing history is required for accurate FIFO credit expiration tracking. "
            "Please add the missing CMP invoice(s) and reload."
        )
        st.stop()

    # --- Run FIFO Simulation ---
    sim = run_fifo_simulation(records)

    # --- Warn if NO Zero-Bank Billing Period Exists ---
    if sim.anchor_idx is None:
        extra_note = (
            " *(Note: the oldest billing period's math suggests the prior month may have ended at "
            "0 banked kWh, so calculations started there—however, adding an older invoice showing "
            "0 Banked Generation is still recommended.)*"
            if sim.inferred_zero_before_first
            else ""
        )
        st.warning(
            "**No Zero-Credit Billing Period Found:** None of the loaded CMP billing periods have "
            "0 Banked Generation. Without a zero-bank starting period, the ages of your earliest "
            "banked credits cannot be determined with certainty. Please add an older CMP invoice "
            f"that includes a billing period with 0 Banked Generation.{extra_note}"
        )

    # --- CMP Verification Confirmation Banner ---
    if sim.anchor_idx is None and not sim.inferred_zero_before_first:
        st.warning(
            f"**Unanchored Calculation:** Oldest loaded period already had "
            f"{fmt_kwh(records[0].banked_gen)} kWh banked. Current comparison: Expired matches "
            f"{sim.expired_matches}/{sim.verified_periods}, Banked matches "
            f"{sim.banked_matches}/{sim.verified_periods}."
        )
    elif sim.all_expired_match and sim.all_banked_match:
        anchor_label = (
            records[sim.anchor_idx].period_str
            if sim.anchor_idx is not None
            else f"Inferred before {records[0].period_str}"
        )
        st.success(
            f"**CMP VERIFICATION CONFIRMED:** Independent FIFO calculation matches CMP's reported "
            f"**Unused Expired Credits** AND **Banked Generation** across all "
            f"**{sim.verified_periods}/{sim.verified_periods}** billing periods since the zero-bank "
            f"anchor (`{anchor_label}`). Total Unused Expired Credits: "
            f"**CMP = {fmt_kwh(sim.total_cmp_expired)} kWh** | "
            f"**Calculated = {fmt_kwh(sim.total_calc_expired)} kWh**."
        )
    else:
        st.error(
            f"**VERIFICATION MISMATCH DETECTED:** Independent FIFO calculation matched CMP's "
            f"Unused Expired Credits on {sim.expired_matches}/{sim.verified_periods} periods "
            f"(Total CMP = {fmt_kwh(sim.total_cmp_expired)} kWh vs Calc = "
            f"{fmt_kwh(sim.total_calc_expired)} kWh) and Banked Generation on "
            f"{sim.banked_matches}/{sim.verified_periods} periods. Check red-highlighted rows in "
            "the **Billing History & CMP Verification** tab."
        )

    # --- KPI Summary Cards ---
    latest_idx = len(records) - 1
    latest_rec = records[-1]
    current_bank = sum(t.remaining_kwh for t in sim.active_tranches)
    expiring_3 = sum(
        t.remaining_kwh
        for t in sim.active_tranches
        if (12 - (latest_idx - t.earned_idx)) <= 3
    )
    loaded_pdfs = sum(1 for r in parse_results if r.records)

    c1, c2, c3, c4, c5 = st.columns(5)
    c1.metric(
        "Current Banked Credits",
        f"{fmt_kwh(current_bank)} kWh",
        f"As of {latest_rec.end_date.strftime('%m/%d/%Y')}",
        delta_color="off",
        border=True,
    )
    c2.metric(
        "Expiring Within 3 Cycles",
        f"{fmt_kwh(expiring_3)} kWh",
        "<= 3 cycles left",
        delta_color="inverse" if expiring_3 > 0 else "off",
        border=True,
    )
    if sim.active_tranches:
        oldest = sim.active_tranches[0]
        cycles_left = 12 - (latest_idx - oldest.earned_idx)
        est_exp_end = add_months(oldest.earned_end, 12)
        c3.metric(
            "Next Credit Expiration",
            f"{fmt_kwh(oldest.remaining_kwh)} kWh",
            f"In {cycles_left} cycle(s) (~{est_exp_end.strftime('%b %Y')})",
            delta_color="off",
            border=True,
        )
    else:
        c3.metric("Next Credit Expiration", "0 kWh", "Bank is empty", delta_color="off", border=True)

    c4.metric(
        "Expired (CMP / Calc)",
        f"{fmt_kwh(sim.total_cmp_expired)} / {fmt_kwh(sim.total_calc_expired)}",
        f"{sim.expired_matches}/{sim.verified_periods} verified",
        delta_color="off",
        border=True,
    )
    c5.metric(
        "Billing Periods",
        f"{len(records)}",
        f"{loaded_pdfs} PDF(s), {duplicates_merged} overlap(s) merged",
        delta_color="off",
        border=True,
    )

    # --- Main Tabs ---
    tab1, tab2, tab3 = st.tabs([
        "Expiration Forecast & Active Tranches",
        "Billing History & CMP Verification",
        "Loaded PDFs & Parser Log",
    ])

    # Tab 1: Active Tranches & 12-Cycle Projection
    with tab1:
        st.subheader("Active Banked Credit Tranches (FIFO Order — Oldest Expiring First)")
        if not sim.active_tranches:
            st.success("Your credit bank is currently empty (0 kWh) — no credits are at risk of expiring.")
        else:
            tranche_rows = []
            cum_kwh = 0.0
            for t in sim.active_tranches:
                age = latest_idx - t.earned_idx
                cycles_left = max(1, 12 - age)
                est_exp_start = add_months(t.earned_start, 12)
                est_exp_end = add_months(t.earned_end, 12)
                cum_kwh += t.remaining_kwh
                avg_needed = cum_kwh / cycles_left
                if cycles_left <= 2:
                    risk = "CRITICAL — Expiring Soon"
                elif cycles_left <= 4:
                    risk = "WARNING — Watch Closely"
                else:
                    risk = "OK"
                tranche_rows.append({
                    "Earned Billing Period": t.earned_period,
                    "Original Surplus (kWh)": fmt_kwh(t.original_kwh),
                    "Remaining (kWh)": fmt_kwh(t.remaining_kwh),
                    "Age (Cycles)": f"{age} / 12",
                    "Cycles Left": cycles_left,
                    "Est. Expiration Period": f"~{est_exp_start.strftime('%m/%d/%Y')} - {est_exp_end.strftime('%m/%d/%Y')}",
                    "Cumulative Net Draw Needed (kWh)": fmt_kwh(cum_kwh),
                    "Avg Net Draw Needed / Cycle": f"{fmt_kwh(avg_needed)} kWh/cycle",
                    "Risk Status": risk,
                })

            tranche_df = pd.DataFrame(tranche_rows)

            def _style_tranche_row(row: pd.Series) -> List[str]:
                if "CRITICAL" in row["Risk Status"]:
                    return ["background-color: #fee2e2; color: #991b1b;"] * len(row)
                if "WARNING" in row["Risk Status"]:
                    return ["background-color: #fef3c7; color: #92400e;"] * len(row)
                return [""] * len(row)

            st.dataframe(
                tranche_df.style.apply(_style_tranche_row, axis=1),
                hide_index=True,
                width="stretch",
            )

        st.divider()
        col_title, col_adj = st.columns([3, 1])
        with col_title:
            st.subheader("12-Cycle Forward Projection (Based on Your Historical Monthly Net Usage)")
        with col_adj:
            extra_usage = st.number_input(
                "Extra Monthly Usage (kWh/mo)",
                min_value=-2000,
                max_value=5000,
                value=0,
                step=50,
                help="Positive values simulate higher usage (burning banked credits faster).",
            )

        steps = project_next_12_cycles(records, sim.active_tranches, float(extra_usage))
        total_proj_exp = sum(s.expiring_kwh for s in steps)
        first_exp = next((s for s in steps if s.expiring_kwh > 1e-6), None)

        if total_proj_exp > 1e-6 and first_exp is not None:
            st.error(
                f"**Projected Expirations (next 12 cycles):** {fmt_kwh(total_proj_exp)} kWh at risk — "
                f"first expiration of **{fmt_kwh(first_exp.expiring_kwh)} kWh** projected in "
                f"**Cycle +{first_exp.cycle_offset}** (`{first_exp.est_period_str}`)."
            )
        else:
            st.success(
                "**Projected Expirations (next 12 cycles):** 0 kWh — your typical monthly usage "
                "(plus any adjustment) is projected to consume all currently banked credits in time."
            )

        forecast_rows = []
        for s in steps:
            src_str = ", ".join(f"{p} ({fmt_kwh(k)} kWh)" for p, k in s.expiring_sources) or "—"
            forecast_rows.append({
                "Cycle +N": f"+{s.cycle_offset}",
                "Estimated Billing Period": s.est_period_str,
                "Projected Net (Gen - Use)": fmt_signed_kwh(s.est_net_kwh),
                "Bank Draw / Add (kWh)": fmt_signed_kwh(s.bank_change_kwh),
                "Projected Ending Bank (kWh)": fmt_kwh(s.ending_bank_kwh),
                "Projected Expiring (kWh)": fmt_kwh(s.expiring_kwh),
                "Expiring Tranche Source(s)": src_str,
            })

        forecast_df = pd.DataFrame(forecast_rows)

        def _style_forecast_row(row: pd.Series) -> List[str]:
            if row["Projected Expiring (kWh)"] != "0":
                return ["background-color: #fee2e2; color: #991b1b;"] * len(row)
            return [""] * len(row)

        st.dataframe(
            forecast_df.style.apply(_style_forecast_row, axis=1),
            hide_index=True,
            width="stretch",
        )

    # Tab 2: Billing History & CMP Verification
    with tab2:
        h_col1, h_col2 = st.columns([4, 1])
        with h_col1:
            st.subheader("Complete Billing History & Independent CMP Verification")
        with h_col2:
            st.download_button(
                label="Download History CSV",
                data=build_csv_bytes(sim),
                file_name="cmp_neb_verification.csv",
                mime="text/csv",
                width="stretch",
            )

        hist_rows = []
        for sr in sim.rows:
            rec = sr.record
            bank_diff = (sr.calc_banked - rec.banked_gen) if sr.calc_banked is not None else None
            exp_diff = (sr.calc_expired - rec.cmp_expired) if sr.calc_expired is not None else None

            if sr.is_pre_anchor:
                status = "Pre-anchor"
            elif sr.is_anchor:
                status = "ZERO-BANK ANCHOR"
            elif sr.bank_match and sr.expired_match:
                status = "OK — Verified"
            elif sr.calc_expired is None:
                status = "Unanchored Start"
            else:
                status = "MISMATCH"

            hist_rows.append({
                "Billing Period": rec.period_str,
                "Usage": fmt_kwh(rec.usage),
                "Self-Gen": fmt_kwh(rec.self_gen),
                "Alloc-Gen": fmt_kwh(rec.allocated_gen),
                "Net (Gen-Use)": fmt_signed_kwh(rec.net_gen),
                "CMP Banked": fmt_kwh(rec.banked_gen),
                "Calc Banked": fmt_kwh(sr.calc_banked),
                "Bank Diff": fmt_signed_kwh(bank_diff) if bank_diff is not None else "—",
                "CMP Expired": fmt_kwh(rec.cmp_expired),
                "Calc Expired": fmt_kwh(sr.calc_expired),
                "Exp Diff": fmt_signed_kwh(exp_diff) if exp_diff is not None else "—",
                "Status": status,
                "Source PDF": rec.source_file,
            })

        hist_df = pd.DataFrame(hist_rows)

        def _style_hist_row(row: pd.Series) -> List[str]:
            st_val = row["Status"]
            if st_val == "ZERO-BANK ANCHOR":
                return ["background-color: #dbeafe; color: #1d4ed8;"] * len(row)
            if st_val == "MISMATCH":
                return ["background-color: #fee2e2; color: #991b1b;"] * len(row)
            if st_val == "Pre-anchor":
                return ["background-color: #f1f5f9; color: #64748b;"] * len(row)
            if st_val == "Unanchored Start":
                return ["background-color: #fef3c7; color: #92400e;"] * len(row)
            return [""] * len(row)

        st.dataframe(
            hist_df.style.apply(_style_hist_row, axis=1),
            hide_index=True,
            width="stretch",
        )

    # Tab 3: Loaded PDFs & Parser Log
    with tab3:
        st.caption(
            f"Source: `{source_label}` | Unique billing periods: **{len(records)}** | "
            f"Overlapping duplicates merged: **{duplicates_merged}**"
        )

        pdf_rows = []
        for pr in parse_results:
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
            pdf_rows.append({
                "PDF File": pr.file_name,
                "Page": str(pr.page_number) if pr.page_number else "—",
                "Rows Extracted": len(pr.records),
                "Allocated Col?": "Yes" if pr.has_allocated_col else "No (set to 0)",
                "Date Range": drange,
                "Notes / Errors": "; ".join(notes_parts) or "Parsed cleanly",
            })

        st.dataframe(pd.DataFrame(pdf_rows), hide_index=True, width="stretch")

        if merge_notes:
            st.subheader("Overlap / Revision Notes")
            st.code("\n".join(merge_notes), language="text")

        st.subheader("Inspect Raw Extracted Section Text")
        selected_name = st.selectbox(
            "Choose a PDF to inspect",
            options=[pr.file_name for pr in parse_results],
        )
        chosen = next(pr for pr in parse_results if pr.file_name == selected_name)
        st.code(chosen.raw_section_text or "(No section text extracted)", language="text")


if __name__ == "__main__":
    main()
