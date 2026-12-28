"""Check the additional CRT witnesses with separating exponents up to 162."""
from itertools import combinations, product
from functools import cache
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "five-covers"))
from upper import polynomial, remainder

INDICES = (2, 3, 6, 18, 54, 162)


def binary_coprime(a, b):
    # Coefficients over F_2, with X^i encoded by bit i.
    while a and b:
        if a.bit_length() < b.bit_length():
            a, b = b, a
        a ^= b << (a.bit_length() - b.bit_length())
    return (a | b) == 1


def coprime_mod(j, h, k, t, p):
    a, b = polynomial(h, t), polynomial(j, k)
    while b:
        a, b = b, remainder(a, b, p)
    return len(a) == 1


def check_indices():
    for j, h in combinations(INDICES, 2):
        for k, t in product(range(1, j), range(1, h)):
            if not binary_coprime((1<<j)+(1<<k)+1, (1<<h)+(1<<t)+1):
                assert any(coprime_mod(j, h, k, t, p) for p in (1009, 1013, 1019))


@cache
def profile(p, x, last):
    assert 1 < x < p and all(p % d for d in range(2, isqrt(p)+1))
    seen, hits = set(), set()
    for j in range(1, last+1):
        y = pow(x, j, p)
        if (y+1) % p in seen:
            hits.add(j)
        seen.add(y)
    return hits, len(seen) == p-1


def check_special(line):
    row = list(map(int, line.split()))
    primes = set(row[::2])
    assert len(row) == 10 and len(primes) == 5
    last = max(INDICES[-1], max(primes))
    # The variable anchor hits 2,8,14,... and 10,16,22,...
    hits = set(range(2, last+1, 6)) | set(range(10, last+1, 6))
    valuations = set()
    for p, x in zip(row[::2], row[1::2]):
        sig, primitive = profile(p, x, last)
        assert len(sig.intersection(INDICES)) == 1
        hits.update(sig)
        if primitive:
            valuations.add((p-1) & -(p-1))
    assert len(valuations) >= 2
    assert hits == set(range(2, last+1))
    return frozenset(primes)
