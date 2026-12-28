"""Verify genuine covers and the transversal lower bound, standard library."""
from math import gcd, isqrt, prod
from pathlib import Path
import sys


def check(line):
    b, *row = map(int, line.split())
    primes, indices = set(row[:6]), set(row[6:])
    assert len(row) == 12 and len(primes) == len(indices) == 6
    assert b >= 2 and min(indices) >= 2 and b*b-b+1 > max(primes)
    previous = 1
    for j in sorted(indices):
        product = prod(b**j + 1 - b**k for k in range(1, j))
        assert gcd(previous, product) == 1
        previous *= product
    covered = set()
    valuations = set()
    for p in primes:
        assert p > 2 and all(p % i for i in range(2, isqrt(p)+1))
        assert b % p
        seen = set()
        for j in range(1, max(primes)+1):
            x = pow(b, j, p)
            if (x+1) % p in seen:
                covered.add(j)
            seen.add(x)
            if j == p-1 and len(seen) == p-1:
                order = p-1
                v = 0
                while order % 2 == 0:
                    v += 1
                    order //= 2
                valuations.add(v)
    assert covered == set(range(2, max(primes)+1))
    assert len(valuations) >= 2
    anchors = {p for p in primes if (b*b-b+1) % p == 0}
    assert len(anchors) == 1 and 2 in indices and b >= 4
    return frozenset(primes-anchors if min(anchors)>7 else primes)


def minimum_check(edges, limit):
    support = sorted(set().union(*edges))
    columns = [sum(1 << i for i, e in enumerate(edges) if p in e) for p in support]
    nodes = 0

    def visit(missing, available, left):
        nonlocal nodes
        nodes += 1
        assert missing, "short transversal"
        if not left:
            return
        ranked = sorted(((columns[i] & missing).bit_count(), i) for i in available)
        if sum(n for n, i in ranked[-left:]) < missing.bit_count():
            return
        pool = missing
        for _ in range(left):
            if not pool:
                break
            bit = pool & -pool
            for i in available:
                if columns[i] & bit:
                    pool &= ~columns[i]
            if pool & bit:
                return
        if pool:
            return
        i = ranked[-1][1]
        rest = available - {i}
        visit(missing & ~columns[i], rest, left-1)
        visit(missing, rest, left)

    visit((1 << len(edges))-1, set(range(len(columns))), limit)
    print("Search nodes", nodes, "lower bound", limit+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    edges = [check(l) for l in Path(sys.argv[1]).read_text().splitlines()]
    print(len(edges), "verified covers", flush=True)
    minimum_check(edges, int(sys.argv[2]))
