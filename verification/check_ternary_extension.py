"""Reproduce the base-3 extension and check overlaps at the old and new joins."""
import json
from pathlib import Path
import sys

from check_powers import BOUND, ROOT, independent

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from power_search import LIMIT, search_band

BASE = 3
PREVIOUS = 43
OVERLAP = 1 << 16


def primary_extension(exponent):
    lo = BASE**(PREVIOUS - 1) + LIMIT + 1
    for k in range(PREVIOUS - 1, exponent):
        hi = min(BASE**exponent, BASE**(k + 1) + LIMIT)
        yield search_band(BASE, k, lo, hi)
        lo = hi + 1


def compare(exponent, primary, independent_hits):
    records = [json.loads(line) for line in (ROOT / "base3.jsonl").read_text().splitlines()]
    cursor = BASE + 1
    for row in records:
        if row["base"] != BASE or row["lo"] != cursor or row["hi"] < cursor:
            raise ValueError("gap or overlap in the archived primary records")
        cursor = row["hi"] + 1
    if cursor != BASE**exponent + 1:
        raise ValueError("wrong endpoint in the archived primary records")
    archived = [row for row in records if row["k"] >= PREVIOUS - 1]
    if json.loads(json.dumps(primary)) != archived:
        raise ValueError("primary extension records differ")

    lower = BASE**PREVIOUS - OVERLAP
    expected = sorted((n, status) for row in records for n, status in row["hits"] if n >= lower)
    if independent_hits != expected:
        raise ValueError("independent search differs from the primary hit list")

    for k in range(PREVIOUS, exponent):
        lo, hi = BASE**k - OVERLAP, BASE**k + OVERLAP
        overlap = search_band(BASE, k - 1, lo, hi)["hits"]
        if overlap != [(n, status) for n, status in independent_hits if lo <= n <= hi]:
            raise ValueError(f"independent and primary overlaps disagree at 3^{k}")
        print(f"Both searches agree on [{lo}, {hi}] around 3^{k}.")
    print(f"Both searches agree on the extension through 3^{exponent} = {BASE**exponent}.")


if __name__ == "__main__":
    exponent = BOUND[BASE]
    records = list(primary_extension(exponent))
    hits = sorted(independent(BASE, exponent, lower=BASE**PREVIOUS - OVERLAP))
    compare(exponent, records, hits)
