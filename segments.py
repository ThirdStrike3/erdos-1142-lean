"""Segmented search on the multipliers of the last forced product."""
from search import prime
from generate import code
from pathlib import Path

M = 43730115
START = (2**44 - 1)//M + 1
STOP = 2**52//M + 1
WIDTH = 2**21
K = 43

def rows():
    for p in range(2, 501):
        if not prime(p) or M % p == 0:
            continue
        excluded = {pow(2, k, p) for k in range(1, K+1)}
        z = sum(1 << i for i in range(p) if M*i % p not in excluded)
        d = ((WIDTH + p - 1)//p).bit_length()
        yield p, z, d

def sieve():
    blocks = [(a, min(WIDTH, STOP-a)) for a in range(START, STOP, WIDTH)]
    live = [(1 << length)-1 for _, length in blocks]
    for p,z,d in rows():
        t = z
        for j in range(d):
            t |= t << (p << j)
        new = [v & (t >> (a % p)) for v,(a,_) in zip(live, blocks)]
        if new != live:
            live = new
            yield (p,z,d), live
        if not any(live):
            return

if __name__ == "__main__":
    for (p,z,d),live in sieve():
        print(p,sum(x.bit_count() for x in live),sum(map(bool,live)))
    for j,x in enumerate(live):
        while x:
            print("survivor",M*(START+j*WIDTH+(x&-x).bit_length()-1))
            x &= x-1
