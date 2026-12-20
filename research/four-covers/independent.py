"""Second check using integer polynomial elimination and reachable unions."""
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

small = {3, 4, 5, 6, 7, 9, 11, 12}
large = small | {13, 15, 17, 18, 19, 21}
answers = {(3, 5, 7, 13, 17, 19), (3, 5, 7, 17, 19, 41)}


def constant(j, k, h, t):
    # Every pseudo-remainder still vanishes at a common root mod p.
    a, b = {j: 1, k: -1, 0: 1}, {h: 1, t: -1, 0: 1}
    while min(max(a), max(b)):
        if max(a) < max(b):
            a, b = b, a
        m, n = max(a), max(b)
        c = {i: v*b[n] for i, v in a.items()}
        for i, v in b.items():
            d = i + m - n
            c[d] = c.get(d, 0) - v*a[m]
        a = {i: v for i, v in c.items() if v}
        assert a
    return abs((a if max(a) == 0 else b)[0])


def factors(n):
    assert n > 0
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def hits(x, p):
    seen = set()
    power = x % p
    for j in range(2, 22):
        seen.add(power)
        power = power*x % p
        if j in large and (power+1) % p in seen:
            yield j


def check_upper():
    for j in large:
        for k in range(1, j):
            assert set(factors(constant(j, k, 2, 1))) <= {2, 3, 7}
    pool = {p for j in small for h in small if j > h
            for k in range(1, j) for t in range(1, h)
            for p in factors(constant(j, k, h, t))}
    for target in sorted(answers):
        unions = [{frozenset()}, set(), set(), set()]
        for p in sorted(pool - set(target) - {2}):
            choices = {frozenset(hits(x, p)) for x in range(p)}
            for i in (3, 2, 1):
                unions[i].update(a | b for b in choices if len(b & small) >= 2
                                 for a in unions[i-1])
        for i in range(3):
            assert all(len(small - a) > 3-i for a in unions[i])
        assert large not in unions[3]
        print(target, 'reachable unions', list(map(len, unions)))


def check_row(b, primes, indices):
    assert b >= 2 and len(set(primes)) == len(set(indices)) == 4
    assert all(2 <= p < b*(b-1)+1 and all(p % i for i in range(2, p)) for p in primes)
    previous = []
    for j in indices:
        assert j >= 2
        values = [b**j-b**k+1 for k in range(1, j)]
        assert all(gcd(x, y) == 1 for x in values for y in previous)
        previous.extend(values)
    # Deterministic finite state. Once seen powers stabilize, wait for
    # the entire vector of current powers to return to its initial state.
    powers = [b % p for p in primes]
    seen = [set() for p in primes]
    start = None
    while True:
        for i, p in enumerate(primes):
            seen[i].add(powers[i])
            powers[i] = powers[i]*b % p
        assert any((v+1) % p in s for v, p, s in zip(powers, primes, seen))
        if start == powers:
            return
        if start is None and all(v in s for v, s in zip(powers, seen)):
            start = powers.copy()


def solve(edges, chosen=()):
    if not edges:
        yield tuple(sorted(chosen))
    elif len(chosen) < 6:
        for p in edges[0]:
            yield from solve([e for e in edges if p not in e], chosen+(p,))


if __name__ == '__main__':
    check_upper()
    edges = []
    for line in Path(__file__).with_name('witnesses.txt').read_text().splitlines():
        b, *row = map(int, line.split())
        check_row(b, row[:4], row[4:])
        edges.append(row[:4])
    assert set(solve(edges)) == answers
    assert all(set(solve(edges[:i]+edges[i+1:])) - answers for i in range(len(edges)))
    print(len(edges), 'rows checked, each deletion admits an extra transversal of size <= 6')
