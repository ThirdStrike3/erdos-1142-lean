# Numerical extension for A067527

This directory extends the numerical search at revision
`8a7623cc885b5b9fda119e464d085ae659e7ac49`, starting at
$3^{45}+1 = 2{,}954{,}312{,}706{,}550{,}833{,}698{,}644$. Both runs reached
$3^{50} = 717{,}897{,}987{,}691{,}852{,}588{,}770{,}249$, inclusive.

For each integer $n$ in the searched interval, a proper divisor of at least
one difference $n-3^e$, for $e ≥ 1$ and $3^e < n$, rules out $n$
under both conventions. The strict convention requires every difference to
be prime. The relaxed convention also allows a difference of 1. An integer
left unresolved makes the executable exit with status 2 and print its value.

## Results

Both runs excluded every integer in the stated interval under both
conventions. There were no unresolved candidates.

| Run | Bands | CRT positions | Residuals rejected by exact trial division | Sum of chunk times |
| --- | ---: | ---: | ---: | ---: |
| Primary | 78 | 6,185,068,524,605 | 3,415 | 623.17 s |
| Check | 78 | 6,185,068,524,605 | 1,468 | 626.97 s |

The audit independently reconstructs the CRT residues and checks the lane and
position counts in each band. The complete logs are [primary.txt](primary.txt)
and [check.txt](check.txt). [audit.txt](audit.txt) records the audit, and
[tests.txt](tests.txt) records agreement with trial division and the pinned
Python programs. The C++ mask test compared 583,680 bits with direct divisor
checks. The mask test ran with address and undefined-behavior sanitizers, and
the Python differential tests ran against the undefined-behavior-sanitized
search binary.

This extends a numerical search. The Lean-checked classification at the
pinned revision ends at $3^{43}$.

Numerical coverage beyond the initial endpoint is documented in [the $3^{52}$ extension](extension52.md).

## Method

- Assign each inclusive band $[L,H]$ an exponent cap $k$. For each
  filter prime $p$, strike (nmod p = 3^emod p) only for
  $1 ≤ e ≤ k$ and $3^e+p < L$. For every such strike,
  $p\mid(n-3^e)$ and $n-3^e > p$.
- The most selective rows form a CRT wheel. Its residues are exactly the
  Cartesian product of the residues kept by those rows. In particular, a
  row with just one allowed residue reduces the scan to one congruence class
  modulo its prime. At the start, the product of these forced moduli is
  $874{,}034{,}770=2\cdot5\cdot7\cdot17\cdot19\cdot29\cdot31\cdot43$.
- For each allowed residue, lift it to the first progression value at or
  above $L$. Enumerate exactly the progression positions at or below $H$.
  The remaining masks group up to three primes. A word combines 64
  progression positions, using the phase of the progression start to index
  the periodic table. The last word is clipped to the exact position count.
- For each residual candidate, trial divisors up to 100,000 are tested on
  each eligible difference. A rejection here requires exact divisibility
  and $p^2 ≤ n-3^e$. The program uses unsigned 128-bit arithmetic for
  the interval and differences. It uses no probable-prime test.
- The second full configuration uses a different threshold margin and filter
  set. It constructs wheel residues by the direct CRT sum and constructs
  the grouped masks by striking arithmetic progressions. The two
  configurations share the packed-word traversal and the residual trial
  division code. The separate Python tests exercise the full program with
  direct trial division at small values and the pinned revision's Python
  search implementations at large power boundaries.

Without the wheel, the first forced product leaves about $8.18\times10^{14}$
multipliers through $3^{50}$. On this Cloud machine the initial run through
$3^{46}$ took 5.68 seconds with two workers, before the second configuration
started. The runner subdivides the large intervals into chunks of at most
$10^{22}$ consecutive integers, keeping an exact record after each chunk.

## Reproduction

From the repository root using GCC 14.2 and Python 3:

```sh
g++ -std=c++20 -O3 -march=native -pthread -Wall -Wextra \
    verification/base3/search.cpp -o /tmp/base3-search
g++ -std=c++20 -O2 -pthread verification/base3/test_masks.cpp -o /tmp/base3-test-masks
/tmp/base3-test-masks
python3 verification/base3/test_search.py /tmp/base3-search
python3 verification/base3/run.py /tmp/base3-search > /tmp/base3-primary.log
python3 verification/base3/run.py /tmp/base3-search --check > /tmp/base3-check.log
python3 verification/base3/audit.py /tmp/base3-primary.log /tmp/base3-check.log
```

The audit checks all band boundaries and counts in the logs. Rerunning the
executables reproduces the search itself. Reported elapsed times include
preparation and search for each chunk and are cumulative within the chunk.
The commands ran on an Intel Xeon Platinum 8573C Cloud instance with a
two-CPU quota. The two searches overlapped, so their reported totals include
contention.
