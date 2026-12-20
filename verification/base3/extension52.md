# Base-3 numerical search above 3^50

The previous numerical search ended at $3^{50} = 717{,}897{,}987{,}691{,}852{,}588{,}770{,}249$.
This search starts at the next integer. It uses the same proper-divisor test for
the strict and relaxed conventions and the same two filter configurations.
The C++ program now accepts endpoints through $3^{52}$. When four dense mask
groups are available, it combines them in one pass through each batch of packed
words. The CRT lane enumeration, mask phases, tail clipping and residual divisor
tests use the earlier search rules.

The first $10^{22}$-integer chunk took about 1.41 seconds in the baseline
primary configuration and 1.38 seconds with the fused mask pass. These
single-chunk timings indicated that scanning both configurations through
$3^{52}$ could fit the time budget on the two-CPU Cloud instance. The paired
runner writes the chunk logs after both searches return success.

## Results

Both configurations completed the inclusive interval
$[717{,}897{,}987{,}691{,}852{,}588{,}770{,}250,\ 6{,}461{,}081{,}889{,}226{,}673{,}298{,}932{,}241]$.
They found zero unresolved candidates under either convention.

| Run | Bands | CRT positions | Residuals rejected by trial division | Sum of chunk times |
| --- | ---: | ---: | ---: | ---: |
| Primary | 577 | 21,484,696,822,220 | 5,239 | 537.41 s |
| Check | 577 | 21,484,696,822,220 | 2,216 | 535.04 s |

The coverage audit rebuilt each CRT wheel from the primes and recomputed
its lane and position counts. The controls checked small values by trial
division and windows at powers of 3 through the final endpoint against
the Python search. The sanitizer runs checked 1,751,040 packed mask bits
against exact divisibility and exercised both numerical configurations
at the boundary windows. The audit rejected a gap, an incorrect CRT
count, an unresolved candidate, and a truncated final band. This is a
numerical exclusion. The configurations share the packed-word scan
and the trial-divisor implementation.

[Complete search logs and control transcripts](through52/)

## Reproduction

From the repository root:

```sh
g++ -std=c++20 -O3 -march=native -pthread -Wall -Wextra \
    verification/base3/search.cpp -o /tmp/ternary52
python3 verification/base3/run_pair.py /tmp/ternary52 /tmp/ternary52-run
python3 verification/base3/audit.py /tmp/ternary52-run/primary.txt \
    /tmp/ternary52-run/check.txt --from-exponent 50 --exponent 52
python3 verification/base3/test_search.py /tmp/ternary52
python3 verification/base3/test_audit.py /tmp/ternary52-run/primary.txt
g++ -std=c++20 -O2 -pthread verification/base3/test_masks.cpp -o /tmp/ternary52-masks
/tmp/ternary52-masks
```

Use a fresh output directory for each run. To reproduce a prefix, give the
runner its final chunk endpoint with `--through` and pass the same endpoint
to the audit with `--completed-through`.
