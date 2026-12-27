"""Check genuine covers and their exact finite transversal number."""
import argparse
from functools import cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path


def minimum_hitting_sets(edges, limit):
    @cache
    def solve(remaining, size):
        if not remaining:
            return frozenset({frozenset()})
        if not size:
            return frozenset()
        support = set().union(*remaining)
        frequency = {p: sum(p in edge for edge in remaining) for p in support}
        if len(remaining) > size * max(frequency.values()):
            return frozenset()
        edge = min(remaining, key=lambda row: (sum(frequency[p] for p in row), sorted(row)))
        return frozenset(tail | {p} for p in edge
                         for tail in solve(tuple(row for row in remaining if p not in row), size - 1))

    for size in range(limit + 1):
        if answers := solve(tuple(edges), size):
            return size, answers
    return None


def witness_rows(path):
    for line in path.read_text().splitlines():
        if line and not line.startswith("#"):
            row = tuple(map(int, line.split()))
            assert len(row) == 11
            yield row[0], row[1:6], row[6:]


def verify_row(base, primes, indices):
    assert base >= 2
    assert len(set(primes)) == len(set(indices)) == 5 and min(indices) >= 2
    assert all(p > 2 and all(p % d for d in range(2, isqrt(p) + 1)) for p in primes)
    assert base*base-base+1 > max(primes)
    assert all(gcd(x, y) == 1 for x, y in combinations(
        [prod(base**j + 1 - base**k for k in range(1, j)) for j in indices], 2))
    periods = []
    profiles = []
    for p in primes:
        if base % p == 0:
            continue
        period = next(k for k in range(1, p) if pow(base, k, p) == 1)
        first = {pow(base, k, p): k for k in range(1, period + 1)}
        profiles.append((p, first))
        periods.append(period)
    assert periods
    for j in range(2, max(periods) + 1 + lcm(*periods)):
        assert any(0 < first.get((pow(base, j, p) + 1) % p, 0) < j
                   for p, first in profiles), (base, primes, j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the witnesses")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path, nargs="?",
                        default=Path(__file__).with_name("witnesses.txt"))
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    edges = set()
    for base, primes, indices in witness_rows(args.witnesses):
        verify_row(base, primes, indices)
        edges.add(frozenset(primes))
    result = minimum_hitting_sets(sorted(edges, key=sorted), args.limit)
    print(len(edges), "verified genuine five-prime covers")
    if result is None:
        print("No transversal of size at most", args.limit)
        raise SystemExit(0)
    minimum, answers = result
    print("Minimum transversal size for these witnesses:", minimum)
    print("Number of minimum transversals:", len(answers))
    print("Lexicographically first transversal:", min(map(sorted, answers)))
