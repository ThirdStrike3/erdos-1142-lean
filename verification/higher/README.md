# Numerical extensions for bases 4 and 5

For each integer n > b, test n − b^k for every positive k with b^k < n.
Strict requires primes throughout. Relaxed allows 1 as well.
Both searches start at b+1 and include the upper endpoint.

| Base | Archived through | Searched through | Strict total | Relaxed total | Additional terms in either list |
| --- | ---: | ---: | ---: | ---: | --- |
| 4 | 4^18 = 68,719,476,736 | 4^19 = 274,877,906,944 | 101 | 103 | 212,973,348,315 (strict) |
| 5 | 5^20 = 95,367,431,640,625 | 5^21 = 476,837,158,203,125 | 66 | 67 | None |

The base 4 term extends both A100348 and A067528 within this search.
The last base 5 term remains 7,726,572 for both conventions.
The relaxed-only terms are 5 and 17 in base 4 and 6 in base 5.
These are finite computational results. The Lean bounds remain unchanged.

## Reproduce

Run here with GCC supporting unsigned 128-bit integers and Python 3.10+
(tested with GCC 14.2 and Python 3.12). Allow several minutes for Python.

```sh
set -eu
work=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Werror scan.cpp -o "$work/scan"
python3 -B replay.py "$work/scan" > "$work/replay.jsonl"
cmp evidence.jsonl "$work/replay.jsonl"
python3 witness.py
```

Each JSON line records one full search. Hit pairs are [n, type] with 2
for strict and 1 for relaxed only. `cpp_checked` counts calls to the final
test, including the directly checked prefixes. `new_hits` restricts the
list to n strictly above `overlap_through`. The standalone witness script
checks the 18 new differences by trying every divisor from 2 through
the integer square root.

## Coverage and independence

* For consecutive powers x and bx, C++ partitions (x, bx] after the
  first 251 integers (or checks the entire interval if shorter).
  On the remainder every relevant difference exceeds 251. Divisibility
  by any prime up to 251 therefore rules out both conventions.
* Starting with stride 1, each wheel prime p splits each progression
  into p progressions by taking its first p entries as starts and
  multiplying the stride by p. Starts beyond the endpoint are skipped.
  The forbidden residues are constant along each resulting progression
  modulo p. For the remaining primes a mask at residue r tests offsets
  0 through 63 along the progression. Consecutive blocks cover every
  remaining position, with an explicit endpoint check on the last block.
* The C++ final test rejects even differences above 2 and failures of
  Fermat's base 2 test. It then uses exhaustive trial division for
  acceptance. Modular products use 128 bits. All other positive values
  fit in 64 bits (powers below 2^49, strides below 2^28, offsets at
  most 64 strides and trial divisor squares below 2^50).
* [Python](../check_powers.py) independently constructs CRT residues,
  uses bands shifted by 402 and geometric masks through prime 397,
  then uses small-prime checks, a product gcd and trial division.
  [Replay](replay.py) compares both complete sorted hit lists, including
  types, and checks the full overlap against the contiguous archived
  [records](../powers/) from commit 6ba60705. Neither search reads
  archived hits to choose candidates.
