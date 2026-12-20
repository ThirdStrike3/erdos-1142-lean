"""Finite certificate for minimum universal sets of four-prime covers.

Python 3.10+, standard library. Run with assertions enabled.
"""
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions to check the certificate")

CORE = frozenset({3, 5, 7, 17, 19})
TARGETS = {CORE | {13}, CORE | {41}}
J = (3, 4, 5, 6, 7, 9, 11, 12)
K = J + (13, 15, 17, 18, 19, 21)
DATA = Path(__file__).with_name("witnesses.txt")


def polynomial(j, k):
    """F(j,k) in increasing coefficient order."""
    assert 0 < k < j
    return [int(i in (0, j)) - int(i == k) for i in range(j + 1)]


def resultant(f, g):
    """Sylvester determinant by fraction-free elimination, as in check_optimal_sets.py."""
    m, n = len(f) - 1, len(g) - 1
    a = [[0]*i + f + [0]*(n-1-i) for i in range(n)]
    a += [[0]*i + g + [0]*(m-1-i) for i in range(m)]
    sign = prev = 1
    for k in range(m + n - 1):
        if not a[k][k]:
            i = next((i for i in range(k+1, m+n) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign = -sign
        for i in range(k+1, m+n):
            for j in range(k+1, m+n):
                x = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(x, prev)
                assert rem == 0
        prev = a[k][k]
    return sign*a[-1][-1]


def prime_divisors(n):
    n = abs(n)
    assert n > 0, "zero resultant gives no restriction"
    factors = set()
    for d in range(2, isqrt(n)+1):
        if d*d > n:
            break
        if n % d == 0:
            factors.add(d)
            while n % d == 0:
                n //= d
    if n > 1:
        factors.add(n)
    return factors


def candidates():
    # This omitted exponent would defeat the reduction.
    assert resultant(polynomial(2, 1), polynomial(8, 1)) == 0
    for j in K:
        for k in range(1, j):
            assert prime_divisors(resultant(polynomial(2, 1), polynomial(j, k))) <= {2, 3, 7}
    primes = set()
    count = 0
    for j, h in combinations(J, 2):
        for k, t in product(range(1, j), range(1, h)):
            primes.update(prime_divisors(resultant(polynomial(j, k), polynomial(h, t))))
            count += 1
    assert (count, len(primes), max(primes)) == (1013, 67, 3203)
    return primes


def signature(p, b):
    """Potential witnesses only. Properness is deliberately relaxed here."""
    powers = [pow(b, i, p) for i in range(1, max(K)+1)]
    return sum(1 << i for i, j in enumerate(K)
               if (powers[j-1]+1) % p in powers[:j-1])


def upper():
    pool = candidates()
    prefix = (1 << len(J)) - 1
    all_bits = (1 << len(K)) - 1
    signatures = {p: {s for b in range(p)
                      if ((s := signature(p, b)) & prefix).bit_count() >= 2}
                  for p in sorted(pool - CORE - {2})}
    for omit in (13, 41):
        rows = [(p, s) for p, group in signatures.items() if p != omit for s in sorted(group)]
        assert all((s & prefix).bit_count() < len(J)-2 for _, s in rows)
        # If a third prime contributes at most one index of J, the first
        # two must jointly supply at least seven. Include the case of
        # only one prime contributing more than one via the test above.
        for (p, x), (q, y) in combinations(rows, 2):
            if p != q:
                assert ((x | y) & prefix).bit_count() < len(J)-1
        survivors = set()
        for (p, x), (q, y), (r, z) in combinations(rows, 3):
            if len({p, q, r}) < 3:
                continue
            union = x | y | z
            if union & prefix == prefix:
                survivors.add((p, q, r))
                assert union != all_bits
        print("Avoiding", sorted(CORE | {omit}), "signatures", len(rows),
              "triples passing J", len(survivors), "passing K", 0)
        print(sorted(survivors))
    return signatures


def witnesses():
    for line in DATA.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        b, p, q, r, s, i, j, k, t = map(int, line.split())
        yield b, (p, q, r, s), (i, j, k, t)


def product_at(b, j):
    return prod(b**j + 1 - b**k for k in range(1, j))


def period_test(b, primes):
    # Every difference is at least b^2-b+1. Strict inequality matters.
    if b*b-b+1 <= max(primes):
        return False
    start = max(primes)
    period = lcm(*(p-1 for p in primes))
    residues = {p: [pow(b, k, p) for k in range(1, p)] for p in primes}
    return all(any((pow(b, j, p)+1) % p in residues[p][:j-1] for p in primes)
               for j in range(2, start+period))


def lower():
    assert not period_test(3, (7,))  # properness fails at equality
    edges = []
    for b, primes, indices in witnesses():
        assert b >= 2 and len(set(primes)) == len(set(indices)) == 4 and min(indices) >= 2
        assert all(prime_divisors(p) == {p} and p > 1 for p in primes)
        assert period_test(b, primes), (b, primes)
        values = [product_at(b, j) for j in indices]
        assert all(gcd(x, y) == 1 for x, y in combinations(values, 2)), (b, indices)
        edges.append(frozenset(primes))
    support = sorted(set().union(*edges))
    assert len(edges) == len(set(edges))
    for size in range(7):
        hits = {frozenset(s) for s in combinations(support, size)
                if all(not e.isdisjoint(s) for e in edges)}
        assert hits == (TARGETS if size == 6 else set())
    print(len(edges), "genuine covers at", len({b for b, _, _ in witnesses()}),
          "bases on", len(support), "primes")
    print("Minimum size 6. All minimum sets:", sorted(sorted(s) for s in hits))


if __name__ == "__main__":
    upper()
    lower()
