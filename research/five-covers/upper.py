"""Unbounded upper check using pair resultants and finite residue signatures."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four-covers"))
from verify import K, polynomial, prime_divisors, resultant


def remainder(f, g, p):
    f = f.copy()
    inverse = pow(g[-1], -1, p)
    while len(f) >= len(g):
        shift = len(f) - len(g)
        scale = f[-1] * inverse % p
        for i, coefficient in enumerate(g):
            f[shift + i] = (f[shift + i] - scale * coefficient) % p
        while f and f[-1] == 0:
            f.pop()
    return f


def common_roots(f, g, p):
    f, g = [x % p for x in f], [x % p for x in g]
    while g:
        f, g = g, remainder(f, g, p)
    if len(f) == 2:
        return (-f[0] * pow(f[1], -1, p) % p,)
    roots = []
    if len(f) > 2:
        for b in range(p):
            value = 0
            for c in reversed(f):
                value = (value*b + c) % p
            if value == 0:
                roots.append(b)
    return roots


def records(indices=K):
    def signature(p, b):
        powers = [pow(b, i, p) for i in range(1, max(indices) + 1)]
        return sum(1 << i for i, j in enumerate(indices)
                   if (powers[j - 1] + 1) % p in powers[:j - 1])

    for j in indices:
        for k in range(1, j):
            factors = prime_divisors(resultant(polynomial(2, 1), polynomial(j, k)))
            assert factors <= {2, 3, 7}
    roots = defaultdict(set)
    for j, h in combinations(indices, 2):
        for k, t in product(range(1, j), range(1, h)):
            f, g = polynomial(j, k), polynomial(h, t)
            for p in prime_divisors(resultant(f, g)) - {2, 3, 7}:
                roots[p].update(common_roots(f, g, p))
    return {p: tuple(sorted({signature(p, b) for b in bases}))
            for p, bases in sorted(roots.items()) if bases}


def possible_cover(avoid, rows, indices=K):
    """A relaxed witness cover of K by at most four distinct primes."""
    choices = [(p, mask) for p, masks in rows.items() if p not in avoid for mask in masks]
    by_bit = [[(p, mask) for p, mask in choices if mask & (1 << i)] for i in range(len(indices))]

    @cache
    def visit(remaining, used, slots):
        if remaining.bit_count() <= slots:
            return ()
        if not slots:
            return None
        bit = min((i for i in range(len(indices)) if remaining & (1 << i)),
                  key=lambda i: len(by_bit[i]))
        rest = visit(remaining & ~(1 << bit), used, slots - 1)
        if rest is not None:
            return rest
        for p, mask in by_bit[bit]:
            if p not in used:
                rest = visit(remaining & ~mask, used | {p}, slots - 1)
                if rest is not None:
                    return (p, *rest)
        return None

    try:
        return visit((1 << len(indices)) - 1, frozenset(), 4)
    finally:
        visit.cache_clear()


def find_upper(rows, size, indices=K):
    """Branch on primes of one relaxed cover missed by the current set."""
    @cache
    def visit(selected):
        missed = possible_cover(selected, rows, indices)
        if missed is None:
            return selected
        if len(selected) == size:
            return None
        for p in missed:
            answer = visit(selected | {p})
            if answer is not None:
                return answer
        return None

    return visit(frozenset({3, 7}))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the resultants")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int, nargs="*")
    parser.add_argument("--size", type=int, default=10)
    parser.add_argument("--extra", type=int, nargs="+", default=[])
    args = parser.parse_args()
    indices = tuple(sorted(set(K) | set(args.extra)))
    rows = records(indices)
    print("Primes with multiple hits:", len(rows), "signatures:", sum(map(len, rows.values())), flush=True)
    if not args.prime:
        result = find_upper(rows, args.size, indices)
        print("Upper certificate:", sorted(result) if result is not None else None)
    else:
        avoid = frozenset(args.prime)
        if not {3, 7} <= avoid:
            parser.error("the exponent-two reduction requires 3 and 7")
        print("Avoided:", sorted(avoid))
        print("Missed known primes (None certifies universality):", possible_cover(avoid, rows, indices))
