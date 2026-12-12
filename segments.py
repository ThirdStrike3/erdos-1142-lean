"""Segmented search on the multipliers of the last forced product."""
from search import prime
from fractions import Fraction

M = 43730115
START = (2**44 - 1)//M + 1
STOP = 2**52//M + 1
WIDTH = 2**21
K = 43

def rows(m=M, k_max=K):
    for p in range(2, 501):
        if not prime(p) or m % p == 0:
            continue
        excluded = {pow(2, k, p) for k in range(1, k_max+1)}
        z = sum(1 << i for i in range(p) if m*i % p not in excluded)
        d = ((WIDTH + p - 1)//p).bit_length()
        yield p, z, d

def tiled(p, z, depth):
    for j in range(depth):
        z |= z << (p << j)
    return z

def sieve(m=M, k=K, first=START, stop=STOP):
    blocks = [(a, min(WIDTH, stop-a)) for a in range(first, stop, WIDTH)]
    live = [(1 << length)-1 for _, length in blocks]
    candidates = sorted(rows(m, k), key=lambda r: (Fraction(r[1].bit_count(), r[0]), r[0]))
    for p,z,d in candidates:
        if 2**k + p >= m * first:
            continue
        t = tiled(p, z, d)
        new = [v & (t >> (a % p)) for v,(a,_) in zip(live, blocks)]
        if new != live:
            live = new
            yield (p,z,d), live
        if not any(live):
            return
    raise ValueError("incomplete sieve")

if __name__ == "__main__":
    for (p,z,d),live in sieve():
        print(p,sum(x.bit_count() for x in live),sum(map(bool,live)))
    for j,x in enumerate(live):
        while x:
            print("survivor",M*(START+j*WIDTH+(x&-x).bit_length()-1))
            x &= x-1
