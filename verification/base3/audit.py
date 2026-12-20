"""Validate contiguous coverage and witness totals in completed search logs."""
import argparse
from bisect import bisect_left, bisect_right
from decimal import Decimal
from functools import cache
from math import isqrt
from pathlib import Path

from run import DEFAULT_EXPONENT, LOWER_EXPONENT, MAX_EXPONENT, intervals

if not __debug__:
    raise RuntimeError("coverage audit requires assertions enabled")


def fields(line):
    return {key: value for key, value in (s.split("=", 1) for s in line.split()[1:])}


@cache
def wheel_residues(modulus, k, margin):
    """Rebuild the wheel independently as the direct sum of CRT contributions."""
    residues = [0]
    remaining = modulus
    for p in range(2, margin + 1):
        if remaining % p:
            continue
        assert all(p % d for d in range(2, isqrt(p) + 1))
        remaining //= p
        assert remaining % p
        power_residues = {3**e % p for e in range(1, k + 1)}
        factor = modulus // p
        basis = factor * pow(factor, -1, p)
        contributions = [basis*r % modulus for r in range(p) if r not in power_residues]
        residues = [(a + b) % modulus for a in residues for b in contributions]
    assert remaining == 1
    return sorted(residues)


def wheel_counts(modulus, residues, lo, hi):
    def count_through(n):
        q, r = divmod(n, modulus)
        return q * len(residues) + bisect_right(residues, r)

    positions = count_through(hi) - count_through(lo - 1)
    if hi - lo + 1 >= modulus:
        return len(residues), positions
    a, b = lo % modulus, hi % modulus
    after_a = len(residues) - bisect_left(residues, a)
    through_b = bisect_right(residues, b)
    return after_a + through_b - (len(residues) if a <= b else 0), positions


def audit(path, exponent, margin, lower_exponent=LOWER_EXPONENT, completed_through=None):
    lower = 3**lower_exponent + 1
    cursor = lower
    endpoint = 3**exponent if completed_through is None else completed_through
    bands = positions = witnessed = 0
    seconds = Decimal(0)
    elapsed = Decimal(0)
    band = None
    chunks = iter(interval for interval in intervals(exponent, lower_exponent)
                  if interval[1] <= endpoint)
    chunk = next(chunks)
    for line in path.read_text().splitlines():
        kind = line.split()[0]
        row = fields(line)
        lo, hi = int(row["lo"]), int(row["hi"])
        if kind == "band":
            assert band is None and lo == cursor and hi <= chunk[1]
            k = int(row["k"])
            assert 3**k + margin < lo
            assert hi == min(chunk[1], 3**(k + 1) + margin)
            modulus = int(row["wheel_modulus"])
            assert modulus > 0
            residues = wheel_residues(modulus, k, margin)
            assert len(residues) == int(row["wheel_residues"])
            expected_lanes, expected_positions = wheel_counts(modulus, residues, lo, hi)
            band = (lo, hi)
        elif kind == "result":
            assert band == (lo, hi) and lo <= hi
            assert int(row["unresolved"]) == 0
            assert int(row["residual"]) == int(row["witnessed"])
            assert int(row["positions"]) == expected_positions
            assert int(row["lanes"]) == expected_lanes
            assert 0 <= int(row["residual"]) <= int(row["positions"])
            bands += 1
            positions += int(row["positions"])
            witnessed += int(row["witnessed"])
            previous = elapsed
            elapsed = Decimal(row["elapsed_seconds"])
            assert elapsed >= previous
            cursor = hi + 1
            band = None
            if hi == chunk[1]:
                seconds += elapsed
                elapsed = Decimal(0)
                chunk = next(chunks, None)
        else:
            raise ValueError(f"Unexpected line: {line}")
    assert chunk is None and band is None and cursor == endpoint + 1
    return dict(lo=lower, hi=cursor - 1, bands=bands,
                positions=positions, witnessed=witnessed, seconds=str(seconds))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    parser.add_argument("check", type=Path)
    parser.add_argument("--exponent", type=int, choices=range(46, MAX_EXPONENT + 1),
                        default=DEFAULT_EXPONENT)
    parser.add_argument("--from-exponent", type=int, default=LOWER_EXPONENT)
    parser.add_argument("--completed-through", type=int,
                        help="require this exact endpoint, at a completed chunk boundary")
    args = parser.parse_args()
    if not LOWER_EXPONENT <= args.from_exponent < args.exponent:
        parser.error("require 45 <= from-exponent < exponent")
    if args.completed_through is not None and not any(
        hi == args.completed_through for _, hi in intervals(args.exponent, args.from_exponent)
    ):
        parser.error("completed endpoint must be a chunk boundary")
    print("primary", audit(args.primary, args.exponent, 467, args.from_exponent,
                           args.completed_through))
    print("check  ", audit(args.check, args.exponent, 523, args.from_exponent,
                           args.completed_through))
