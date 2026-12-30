"""Generate checked joint-root data for the three-prime upper bound."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'five-covers'))
from generate_five import identity, polynomial, prime_divisors, subtract
from upper import common_roots

pairs = [(3,4),(3,5),(3,6),(3,7),(3,9),(3,15),(3,33),(4,5),
         (4,9),(4,15),(4,33),(5,7),(5,9),(6,18)]


def linear(f, g):
    # Stop fraction-free elimination as soon as the combination is affine.
    a, b = (f, [1], []), (g, [], [1])
    while min(len(a[0]), len(b[0])) > 2:
        if len(a[0]) < len(b[0]):
            a, b = b, a
        m, n, d = b[0][-1], a[0][-1], len(a[0])-len(b[0])
        a = [subtract(x, y, m, n, d) for x, y in zip(a, b)]
        scale = gcd(*(c for row in a for c in row))
        a = [[c//scale for c in row] for row in a]
    return a if len(a[0]) <= 2 else b


def generate(pairs, stats):
    for j, h in pairs:
        roots, certs = set(), []
        for k, t in product(range(1, j), range(1, h)):
            f, g = polynomial(j, k), polynomial(h, t)
            stats["inner pairs"] += 1
            c, u, v = identity(f, g)
            line, w, z = linear(f, g)
            factors = sorted(prime_divisors(c))
            for p in factors:
                xs = common_roots(f, g, p)
                roots.update((x, p) for x in xs)
                if len(line) == 2 and line[1] % p:
                    assert any((line[0]+line[1]*x) % p == 0 for x in xs)
                    stats["affine cases"] += 1
                else:
                    stats["exceptional cases"] += 1
                    stats["residues scanned"] += p
                    stats["largest exceptional prime"] = max(stats["largest exceptional prime"], p)
            certs.append(':'.join(' '.join(map(str, a)) for a in [factors, u, v, w, z]))
        yield ';'.join([f'{j} {h}', ' '.join(f'{x} {p}' for x,p in sorted(roots)), *certs])


def verify(pairs, p):
    stats = Counter()
    data = ('\n'.join(generate(pairs, stats))+'\n').encode()
    if sys.argv[1:] == ['--write']:
        p.write_bytes(data)
    elif p.read_bytes().replace(b'\r\n',b'\n') != data:
        raise SystemExit('Certificate mismatch')
    print(len(data),'bytes')
    print(dict(stats))


if __name__ == '__main__':
    verify(pairs, HERE/'triple-joint.txt')
