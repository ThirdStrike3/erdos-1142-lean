"""Standalone direct check of the additional base 4 term."""
from math import isqrt

n = 212_973_348_315
if not 4**18 < n <= 4**19:
    raise ValueError(n)
for k in range(1, 19):
    d = n - 4**k
    if d < 2 or any(d % j == 0 for j in range(2, isqrt(d) + 1)):
        raise ValueError((k, d))
    print(f"{n} - 4^{k} = {d} is prime")
