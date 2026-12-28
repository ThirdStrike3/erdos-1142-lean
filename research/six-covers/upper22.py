"""Exact upper certificate. Recompute all resultants without search data."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "five-covers"))
from upper import K, polynomial, prime_divisors, common_roots, resultant

TARGET = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
          61, 67, 73, 79, 101, 113}
FIRST = K + (23, 25, 27, 29, 31, 33)
TESTS = frozenset(j for j in range(3, 181) if j == 4 or j % 6 not in (2, 4))
nodes = Counter()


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
    return frozenset(hits & TESTS)


@cache
def pair(j, h):
    options = set()
    for k, t in product(range(1, j), range(1, h)):
        f, g = polynomial(j, k), polynomial(h, t)
        r = resultant(f, g)
        assert r, (j, h, k, t)
        for p in prime_divisors(r) - TARGET - {2}:
            for x in common_roots(f, g, p):
                hits = signature(p, x)
                assert {j, h} <= hits
                options.add((p, hits))
    return options


def exclude(missing, slots, used):
    nodes[slots] += 1
    assert missing, used
    if not slots:
        return
    indices = [j for j in FIRST if j in missing]
    if len(indices) <= slots:
        indices = sorted(j for j in missing if j <= 50 and
                         not (j == 30 and 6 in missing))
    chosen = indices[:slots+1]
    assert len(set(chosen)) == slots+1 and set(chosen) <= missing
    options = set()
    for j, h in combinations(chosen, 2):
        options.update(pair(j, h))
    for p, hits in options:
        if p not in used:
            exclude(missing - hits, slots-1, used | {p})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(TARGET) == 22
    reserve()
    exclude(TESTS, 5, set())
    print("Upper bound", len(TARGET), sorted(TARGET))
    print(pair.cache_info(), sorted(nodes.items()))
