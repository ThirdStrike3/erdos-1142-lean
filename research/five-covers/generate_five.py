"""Generate untrusted inputs for FiveUpper.lean with Python 3.10+."""
from itertools import combinations, product
from math import gcd
from pathlib import Path

from universal_ten import K, TESTS, TARGET, signature
from upper import common_roots, polynomial, prime_divisors

HERE = Path(__file__).resolve().parent
EARLY = K[:12]


def subtract(a, b, m, n, shift):
    out = [m*x for x in a] + [0]*max(0, len(b)+shift-len(a))
    for i, y in enumerate(b):
        out[i+shift] -= n*y
    while out and not out[-1]:
        out.pop()
    return out


def identity(f, g):
    # Each triple (r,u,v) maintains r = u*f + v*g.
    a, b = (f, [1], []), (g, [], [1])
    while len(a[0]) > 1 and len(b[0]) > 1:
        if len(a[0]) < len(b[0]):
            a, b = b, a
        m, n, d = b[0][-1], a[0][-1], len(a[0])-len(b[0])
        a = [subtract(x, y, m, n, d) for x, y in zip(a, b)]
        assert a[0]
        scale = gcd(*(c for row in a for c in row))
        a = [[c//scale for c in row] for row in a]
    r, u, v = a if len(a[0]) == 1 else b
    return r[0], u, v


def generate():
    masks = set()
    pool = set()
    tables = []
    for j, h in [*((2, h) for h in TESTS), *combinations(EARLY, 2)]:
        table = []
        for k, t in product(range(1, j), range(1, h)):
            f, g = polynomial(j, k), polynomial(h, t)
            c, u, v = identity(f, g)
            factors = prime_divisors(c)
            if j == 2:
                assert factors <= {2, 3, 7}
            else:
                pool.update(factors)
                for p in factors - TARGET - {2}:
                    for x in common_roots(f, g, p):
                        masks.add(sum(1 << i for i in signature(p, x)))
            table.append(' '.join(map(str, u)) + ':' + ' '.join(map(str, v)))
        tables.append(';'.join(table))
    rest = sum(1 << j for j in TESTS[len(EARLY):])
    masks.update(rest | (1 << j) for j in EARLY)
    maximal = sorted(m for m in masks if not any(m != n and m | n == n for n in masks))
    yield ' '.join(map(str, sorted(pool)))
    yield ' '.join(map(str, maximal))
    yield from tables


if __name__ == '__main__':
    (HERE/'five-tables.txt').write_text('\n'.join(generate())+'\n', encoding='ascii', newline='\n')
