"""Exact A067530 search. Standard Python 3.10+, one process."""
from math import factorial, isqrt
import sys

BOUND = factorial(16)
BLOCK = 1 << 21
WHEEL = 2310
LIMIT = 211
FACT = [factorial(j) for j in range(2, 17)]


def prime(n):
    if n < 2 or pow(2, n, n) != 2 % n:
        return False
    return all(n % d for d in range(2, isqrt(n)+1))


def term(n):
    for f in reversed(FACT):
        if f >= n or n-f == 1:
            continue
        if pow(2, n-f, n-f) != 2 % (n-f):
            return False
    return all(n-f == 1 or prime(n-f) for f in FACT if f < n)


def band(lo, hi):
    # Only sieve with differences strictly greater than every sieving prime.
    offsets = [f for f in FACT if f+LIMIT < lo]
    primes = [p for p in range(2, LIMIT+1) if prime(p)]
    wheel = [r for r in range(WHEEL) if all((r-f) % p
             for p in primes if WHEEL % p == 0 for f in offsets)]
    step = WHEEL
    if lo > factorial(11):
        for p in (13, 17, 19):
            residues = {f % p for f in offsets}
            wheel = [x for r in wheel for x in range(r, step*p, step)
                     if x % p not in residues]
            step *= p
    masks = []
    for p in primes:
        if step % p == 0:
            continue
        inv = pow(step, -1, p)
        banned = {(f*inv) % p for f in offsets}
        pattern = sum(1 << i for i in range(p) if i not in banned)
        # p bytes encode eight identical p-bit periods.
        raw = sum(pattern << (j*p) for j in range(8)).to_bytes(p, 'little')
        masks.append((p, inv, int.from_bytes(raw*((BLOCK//8)//p+2), 'little')))
    survivors = 0
    found = []
    for r in wheel:
        first = (lo-r+step-1)//step
        end = (hi-r)//step+1
        for start in range(first, end, BLOCK):
            size = min(BLOCK, end-start)
            bits = (1 << size)-1
            for p, inv, mask in masks:
                bits &= mask >> ((start+r*inv) % p)
            survivors += bits.bit_count()
            # Work in short pieces to avoid repeated full-length subtraction.
            data = bits.to_bytes((size+7)//8, 'little')
            for pos in range(0, len(data), 512):
                word = int.from_bytes(data[pos:pos+512], 'little')
                while word:
                    bit = word & -word
                    n = r+step*(start+8*pos+bit.bit_length()-1)
                    if term(n):
                        found.append(n)
                    word -= bit
    print(lo, hi, len(offsets), len(wheel), survivors, sorted(found), flush=True)
    return sorted(found)


def search(end):
    if not 3 <= end <= BOUND:
        raise ValueError("Supported endpoints are 3 through 16!")
    first = factorial(6)+LIMIT+1
    result = [n for n in range(3, min(end+1, first)) if term(n)]
    stops = [f+LIMIT+1 for f in FACT if first <= f+LIMIT+1 <= end]+[end+1]
    for lo, stop in zip(stops, stops[1:]):
        result.extend(band(lo, stop-1))
    return result


if __name__ == "__main__":
    terms = search(int(sys.argv[1]) if len(sys.argv)>1 else BOUND)
    print(len(terms), terms)
