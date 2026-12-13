"""Independently check the finite residue rows by a direct period replay."""
import csv
import re
from itertools import combinations
from math import lcm
from pathlib import Path


def witness(base, primes, j):
    return any((difference := base**j + 1 - base**k) > p
               and difference % p == 0
               for p in primes for k in range(1, j))


def cover(base, primes):
    if not primes:
        return False
    # Past this cutoff, the least positive exponent for any attained
    # residue is eligible, and every difference exceeds every prime.
    start = max(primes) + 1
    period = lcm(*(p - 1 for p in primes))
    early = 2
    while base**(early-1) * (base-1) + 1 <= max(primes):
        if not witness(base, primes, early):
            return False
        early += 1
    powers = {p: pow(base, early, p) for p in primes}
    attained = {p: {pow(base, k, p) for k in range(1, early)} for p in primes}
    for j in range(early, start + period):
        if not any((powers[p] + 1) % p in attained[p] for p in primes):
            return False
        for p in primes:
            attained[p].add(powers[p])
            powers[p] = powers[p] * base % p
    return True


def main():
    table = Path(__file__).with_name("finite-7-without-5.csv")
    seen = set()
    for row in csv.DictReader(table.open()):
        p, q, r, modulus, base = map(int, row.values())
        primes = p, q, r
        assert modulus == p * q * r and 5 <= base < modulus
        assert (primes, base) not in seen
        seen.add((primes, base))
        assert cover(base, primes)
        for pair in combinations(primes, 2):
            assert not cover(base, pair)
    assert len(seen) == 64
    lean_rows = table.with_name("CoverSevenFinite.lean").read_text()
    literal = re.search(r"def sevenFiniteRows .* := \[([^\]]*)\]", lean_rows)
    assert literal
    declared = [tuple(map(int, row.split(","))) for row in
                re.findall(r"\((\d+, \d+, \d+, \d+)\)", literal[1])]
    expected = {(q, r, p*q*r, base) for (p, q, r), base in seen}
    assert len(declared) == len(expected) and set(declared) == expected
    assert not witness(3, (7,), 2)  # A divisor equal to the difference fails.
    assert witness(10, (7,), 2)
    assert not witness(10, (103,), 2)
    print("Direct full-period checks passed for 64 rows, with Lean CSV agreement, all 192 prime removals, and early threshold controls.")


if __name__ == "__main__":
    main()
