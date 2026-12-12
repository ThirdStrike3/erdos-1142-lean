"""Independent verifier. Run from any directory with Python 3.10+.

Use different band boundaries, direct CRT sums, and geometric-series
masks. Only the proposed bounds and hit lists come from the search.
"""
import json
from math import isqrt, prod, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "powers"
BOUND = {3: 45, 4: 18, 5: 20}
PRIMES = [i for i in range(2, 10001) if all(i % d for d in range(2, isqrt(i)+1))]
BATCH = prod(PRIMES)


def exact(b, n):
    x = b
    relaxed = False
    unresolved = []
    while x < n:
        d = n-x
        if d == 1:
            relaxed = True
        elif d <= 10000:
            if d not in PRIMES:
                return 0
        elif gcd(d, BATCH) > 1:
            return 0
        elif d >= 10001**2:
            unresolved.append(d)
        x *= b
    for d in sorted(unresolved):
        if any(d % f == 0 for f in range(10001, isqrt(d)+1, 2)):
            return 0
    return 1 if relaxed else 2


def independent(b, exponent, lower=None):
    # For each power use primes <= 397 with an extra safety margin.
    stop = b**exponent+1
    lower = b+1 if lower is None else max(b+1, lower)
    first = max(lower, min(stop, b+402))
    for n in range(lower, min(first, stop)):
        if (t := exact(b, n)):
            yield n, t
    for k in range(1, exponent):
        if first >= stop:
            break
        end = min(stop, b**(k+1)+402)
        if end <= first:
            continue
        allowed = {}
        for p in PRIMES:
            if p > 397:
                break
            keep = set(range(p))
            r = 1
            for _ in range(k):
                r = r*b % p
                keep.discard(r)
            allowed[p] = keep
        order = sorted(allowed, key=lambda p: (len(allowed[p]) != 1, len(allowed[p])/p))
        step = 1
        wheel = []
        while order and (len(allowed[order[0]]) == 1 or end-first > step*1048576):
            p = order.pop(0)
            step *= p
            wheel.append(p)
        # Enumerate absolute residues modulo the full stride.
        starts = [0]
        for p in wheel:
            q = step//p
            basis = q*pow(q, -1, p)
            starts = [(x+basis*y) % step for x in starts for y in allowed[p]]
        size = (end-first-1)//step+1
        masks = []
        for p in order:
            word = sum(1 << i for i in range(p) if step*i % p in allowed[p])
            repeats = (size-1)//p+2
            masks.append((p, pow(step, -1, p), word * (((1 << (p*repeats))-1)//((1 << p)-1))))
        for r in starts:
            a = first + (r-first) % step
            if a >= end:
                continue
            length = (end-a-1)//step+1
            bits = (1 << length)-1
            for p, inv, mask in masks:
                bits &= mask >> ((a % p)*inv % p)
                if bits.bit_count() <= 2:
                    break
            while bits:
                j = bits.bit_length()-1
                n = a+step*j
                if (t := exact(b, n)):
                    yield n, t
                bits -= 1 << j
        first = end


def verify(b, e):
    records = [json.loads(line) for line in (ROOT / f"base{b}.jsonl").read_text().splitlines()]
    cursor = b+1
    expected = []
    for row in records:
        if row["base"] != b or row["lo"] != cursor or row["hi"] < cursor:
            raise ValueError("gap or overlap")
        cursor = row["hi"]+1
        expected.extend(map(tuple, row["hits"]))
    if cursor != b**e+1:
        raise ValueError("wrong endpoint")
    actual = sorted(independent(b, e))
    if actual != expected:
        raise ValueError((b, set(actual) ^ set(expected)))
    print(f"base {b} through {b**e}: {len(actual)} relaxed, "
          f"{sum(t==2 for n,t in actual)} strict, last {actual[-1][0]}", flush=True)


if __name__ == "__main__":
    for base, exponent in BOUND.items():
        verify(base, exponent)
