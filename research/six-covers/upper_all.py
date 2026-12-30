"""Exact upper certificate. Recompute all resultants without search data."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "five-covers"))
from upper import K, polynomial, prime_divisors, common_roots, resultant

EXAMPLE = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
          61, 67, 73, 79, 101, 113}
FIRST = K + (23, 25, 27, 29, 31, 33)
TESTS = frozenset(j for j in range(3, 181) if j == 4 or j % 6 not in (2, 4))
nodes = Counter()
resultant_stats = Counter()


def reserve():
    powers = [(1, 0)]
    for _ in range(max(TESTS)):
        a, b = powers[-1]
        powers.append((-b, a+b))
    for j in TESTS:
        for k in range(1, j):
            a = powers[j][0]+1-powers[k][0]
            b = powers[j][1]-powers[k][1]
            norm = a*a+a*b+b*b
            assert norm and prime_divisors(norm) <= {2, 3, 7}


@cache
def signature(p, x):
    seen, hits = set(), set()
    a = 1
    for j in range(1, max(TESTS)+1):
        a = a*x % p
        if (a+1) % p in seen:
            hits.add(j)
        seen.add(a)
    return sum(1 << j for j in hits & TESTS)


@cache
def pair(j, h):
    options = set()
    for k, t in product(range(1, j), range(1, h)):
        f, g = polynomial(j, k), polynomial(h, t)
        r = resultant(f, g)
        assert r, (j, h, k, t)
        factors = prime_divisors(r)
        resultant_stats['count'] += 1
        resultant_stats['absolute maximum'] = max(resultant_stats['absolute maximum'], abs(r))
        resultant_stats['largest prime'] = max(resultant_stats['largest prime'], max(factors, default=1))
        for p in factors - COMMON - {2}:
            for x in common_roots(f, g, p):
                hits = signature(p, x)
                assert (hits >> j) & (hits >> h) & 1
                options.add((p, min(x, pow(x, -1, p)), hits))
    return options



@cache
def options(chosen):
    result = set()
    for j, h in combinations(chosen, 2):
        result.update(pair(j, h))
    return sorted(result)


@cache
def choices(missing, slots):
    indices = [j for j in FIRST if missing >> j & 1]
    if len(indices) <= slots:
        indices = [j for j in range(3, 51) if missing >> j & 1
                   and not (j == 30 and missing >> 6 & 1)]
    chosen = tuple(indices[:slots+1])
    assert len(set(chosen)) == slots+1
    return options(chosen)


@cache
def late_failure(rows):
    powers = [1] * len(rows)
    seen = [set() for _ in rows]
    for j in range(1, 100001):
        hit = False
        for i, (p, x) in enumerate(rows):
            powers[i] = powers[i]*x % p
            hit |= (powers[i]+1) % p in seen[i]
            seen[i].add(powers[i])
        if j > 180 and j % 6 not in (2, 4) and not hit:
            # The anchor norm at j,k depends only on j,k modulo 6.
            # All six k classes were already tested at 12,13,15,17.
            return j
    raise AssertionError(rows)


def exclude(missing, slots, used, active):
    nodes[slots] += 1
    if not slots:
        if not missing:
            failures.add(late_failure(tuple(sorted(used.items()))))
        return
    for p, x, hits in choices(missing, slots):
        if p in used:
            continue
        remaining = active & permitted.get(p, ALL)
        if remaining:
            exclude(missing & ~hits, slots-1, used | {p:x}, remaining)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show-misses", action="store_true",
                        help="list distinct first misses beyond 180 at surviving leaves")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    sets = [set(map(int, line.split())) for line in
            Path(__file__).with_name("sets.txt").read_text().splitlines()]
    assert sets
    from math import isqrt
    for target in sets:
        assert len(target) == 22 and {3, 7} <= target
        assert all(p > 1 and all(p%d for d in range(2, isqrt(p)+1)) for p in target)
    COMMON = set.intersection(*sets)
    ALL = (1 << len(sets))-1
    permitted = {p: sum(1 << i for i, s in enumerate(sets) if p not in s)
                 for p in set.union(*sets)}
    failures = set()
    reserve()
    exclude(sum(1 << j for j in TESTS), 5, {}, ALL)
    print("Verified", len(sets), "upper bounds", sorted(nodes.items()))
    print(dict(resultant_stats))
    print(pair.cache_info(), "last failure", max(failures, default=0))
    if args.show_misses:
        print("First misses beyond 180:", sorted(failures))
