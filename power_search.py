"""Exact bounded search for n-b^k prime (also allowing 1), b >= 2.

Each closed band starts above b^k + LIMIT. All modular exclusions
therefore exhibit a proper divisor, even immediately after a power.
The short prefix and sparse survivors use exact trial division.
"""
from fractions import Fraction
from math import isqrt, prod
from functools import cache
import argparse
import json

LIMIT = 467
WIDTH = 1 << 21


def primes(n):
    sieve = bytearray([1]) * (n+1)
    for p in range(2, n+1):
        if sieve[p]:
            yield p
            sieve[p*p::p] = bytes(len(range(p*p, n+1, p)))


PRIMES = tuple(primes(LIMIT))


@cache
def small_primes():
    return tuple(primes(100000))


def powers(b, n):
    x = b
    while x < n:
        yield x
        x *= b


def classify(b, n):
    """Return 0 for rejected, 1 for relaxed only and 2 for strict."""
    if n <= b:
        return 0
    diffs = [n-x for x in powers(b, n)]
    for p in small_primes():
        if p*p > diffs[0]:
            break
        if any(d > p and d % p == 0 for d in diffs):
            return 0
    # Never accept a probable prime. This path is rare for large n.
    for d in diffs:
        if any(d % p == 0 for p in range(100001, isqrt(d)+1, 2)):
            return 0
    return 1 if diffs[-1] == 1 else 2


def filters(b, k):
    for p in PRIMES:
        bad = {pow(b, i, p) for i in range(1, k+1)}
        yield p, tuple(r for r in range(p) if r not in bad)


def plan(b, k, length, width=WIDTH):
    rows = sorted(filters(b, k), key=lambda r: (Fraction(len(r[1]), r[0]), r[0]))
    wheel = [r for r in rows if len(r[1]) == 1]
    rest = [r for r in rows if len(r[1]) > 1]
    step = prod(p for p, _ in wheel)
    while length > width * step:
        p, residues = rest.pop(0)
        wheel.append((p, residues))
        step *= p
    return wheel, rest, step


def branches(start, stop, wheel, step=1):
    if start >= stop:
        return
    if not wheel:
        yield start
        return
    (p, residues), *tail = wheel
    inv = pow(step, -1, p)
    for r in residues:
        digit = (r-start)*inv % p
        yield from branches(start+step*digit, stop, tail, step*p)


def patterns(rows, step, width):
    for p, kept in rows:
        inv = pow(step, -1, p)
        mask = sum(1 << (r*inv % p) for r in kept)
        size = p
        while size < width+p:
            mask |= mask << size
            size *= 2
        yield p, inv, mask


def search_band(b, k, lo, hi, width=WIDTH):
    assert b**k + LIMIT < lo <= hi
    wheel, rest, step = plan(b, k, hi-lo+1, width)
    size = (hi-lo)//step + 1
    masks = list(patterns(rest, step, size))
    found = []
    total = checked = leaves = 0
    for a in branches(lo, hi+1, wheel):
        length = (hi-a)//step + 1
        total += length
        leaves += 1
        live = (1 << length)-1
        for p, inv, mask in masks:
            live &= mask >> (a*inv % p)
            if not live:
                break
        while live:
            bit = live & -live
            live ^= bit
            n = a + step*(bit.bit_length()-1)
            checked += 1
            status = classify(b, n)
            if status:
                found.append((n, status))
    return dict(base=b, k=k, lo=lo, hi=hi, stride=step, leaves=leaves,
                positions=total, trial=checked, hits=sorted(found))


def run(b, exponent, width=WIDTH):
    if b < 2 or exponent < 1 or width < 1:
        raise ValueError("invalid base, exponent or width")
    end = b**exponent
    hi = min(end, b+LIMIT)
    hits = [(n, t) for n in range(b+1, hi+1) if (t := classify(b, n))]
    yield dict(base=b, k=0, lo=b+1, hi=hi, hits=hits)
    for k in range(1, exponent):
        if hi == end:
            break
        lo, hi = hi+1, min(end, b**(k+1)+LIMIT)
        yield search_band(b, k, lo, hi, width)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("exponent", type=int)
    parser.add_argument("--width", type=int, default=WIDTH)
    args = parser.parse_args()
    for result in run(args.base, args.exponent, args.width):
        print(json.dumps(result), flush=True)
