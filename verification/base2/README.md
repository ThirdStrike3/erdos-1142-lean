# Base 2 numerical exclusion through 2^128

The search extends the base 2 exclusion from the pinned Lean repository revision
`8a7623cc885b5b9fda119e464d085ae659e7ac49`. The numerical interval is
**[83076749736557242056487941267521537, 340282366920938463463374607431768211456]**.
It starts at 2^116 + 1 and includes 2^128. The extension from branch commit
`6948b3083a3a07545324eadfd3985d70478aa936` covers the consecutive bands from
2^121 + 1 through 2^128. Combined with the preceding Lean result through 2^116, this gives the following lists through 2^128 for n > 2.

| Convention | Terms |
|---|---|
| [A067526](https://oeis.org/A067526), every n − 2^k is prime or 1 | 3, 4, 5, 7, 9, 15, 21, 45, 75, 105 |
| [A039669](https://oeis.org/A039669), every n − 2^k is prime | 4, 7, 15, 21, 45, 75, 105 |

Both use positive exponents with 2^k < n. The search above 2^116 excludes the
relaxed convention directly, so it also excludes the strict one. The A039669
entry credits Max Alekseyev with an earlier exclusion below 2^120. The
extension here is a reproducible numerical result. The existing Lean
classification bound in the pinned revision is 2^116. Values above 2^128 remain
outside this computation.

## Exact exclusions and coverage

For every prime q whose nonzero residues are all powers 2^e with 1 ≤ e < q,
a qualifying n above 2^(q−1) + q must be a multiple of q. Otherwise one of those
powers gives a positive difference divisible by q and strictly greater than q.
Both implementations derive the product independently. In these bands the
product is 501298473603407557935, over q = 3, 5, 11, 13, 19, 29, 37, 53, 59, 61,
67, 83, 101 and 107.

For each band (2^b, 2^(b+1)], write n = m i. The exact multiplier interval is
[⌊2^b/m⌋+1, ⌊2^(b+1)/m⌋+1). A filter for prime p discards an entire residue
class r of i if m r ≡ 2^e mod p and 2^e + p < m times the first multiplier.
This strict inequality supplies a proper divisor for every discarded candidate.
The programs use e from 1 through b, which suffices for an exclusion.
They use exact integer arithmetic for all endpoints, powers, residue tests
and divisor checks. The C++ primary uses unsigned 128-bit values in n
coordinates and unsigned 64-bit values in multiplier coordinates. In the last
band, it divides 2^128 − 1 by the forced product to compute the last multiplier.
The quotient is identical to ⌊2^128/m⌋ because the odd product m is greater
than one and cannot divide 2^128. The Python planner divides 2^128 directly.
The endpoint test compares both the multiplier bound and the reported 2^128
endpoint against Python's exact integers.

| b | First multiplier, inclusive | Stop multiplier, exclusive |
|---:|---:|---:|
| 116 | 165723125265851 | 331446250531702 |
| 117 | 331446250531702 | 662892501063403 |
| 118 | 662892501063403 | 1325785002126806 |
| 119 | 1325785002126806 | 2651570004253611 |
| 120 | 2651570004253611 | 5303140008507222 |
| 121 | 5303140008507222 | 10606280017014443 |
| 122 | 10606280017014443 | 21212560034028885 |
| 123 | 21212560034028885 | 42425120068057770 |
| 124 | 42425120068057770 | 84850240136115539 |
| 125 | 84850240136115539 | 169700480272231078 |
| 126 | 169700480272231078 | 339400960544462156 |
| 127 | 339400960544462156 | 678801921088924311 |

`search.cpp` combines the surviving residues using successive CRT lifts with
wheel (2, 131, 139, 149, 163, 173). Both wheels add 179 from band 121 onward.
Each CRT leaf is one progression of possible multipliers. Contiguous tables of periodic 64-bit masks apply the next ten
filters in each progression. Any surviving set bit is checked by the remaining
filters. These scalar exclusions also check the computed difference directly.
Every CRT leaf must be visited for a complete run.

`plan.py` builds all residue filters independently by modular inversion in
Python. It uses a different wheel (2, 131, 139, 149, 163, 197) and the full-product
CRT formula to precompute its terms. `check.cpp` enumerates the sums of these
terms and builds its masks by successive additions in each residue ring. The
two implementations therefore differ in wheel, CRT construction, endpoint
rounding within each progression and mask construction.

## Reproduction and controls

From the repository root run `bash verification/base2/reproduce.sh` with a
C++20 compiler supporting unsigned 128-bit integers and Python 3.8 or later.
The script stops on a pipeline failure or unresolved candidate and runs both
complete enumerations. Use `bash verification/base2/reproduce.sh 121 127` to
reproduce only the seven newer bands or specify any pair of inclusive band
indices from 116 to 127. The script uses temporary binaries and `CXX` selects
the compiler. Compare the counters and endpoints to the saved logs. Timings
can vary. Run `python3 verification/base2/audit_logs.py` to validate the saved
logs against the exact endpoints and expected leaf counts.

The unit tests compare both programs with scalar searches on slices at the
outer boundaries and around a known survivor. The pilot with primes through
467 stops in band 117 at multiplier 558847850738933. The exact witness is

```text
280149574551972051420911946757583355 − 2^95
    = 487 × 575255718558297318868055749457101.
```

Both engines and the scalar check recover the multiplier with the smaller
prime cap, then exclude it with the production cap of 2000. Tests also check
the strict critical-prime thresholds and verify endpoint rounding at all bands.

The independent planner initially counted the power set modulo 2 by size,
which incorrectly admitted 2 into the forced product. The wheel then failed to
initialize. Requiring equality with the set of nonzero residues corrected the
check. Boundary tests validate the resulting product.

## Run evidence

A 10,000-leaf pilot for band 120 at cap 467 took 2.91 s with a five-modulus
wheel, 0.017 s with six, and 0.00051 s with seven. Extrapolating by the number
of CRT leaves gave about 76 s, 24 s and 41 s, respectively. The six-modulus
wheel was used for the original run through 2^121. These were cost estimates from bounded pilots.

Both original runs used GCC 14.2.0 on x86-64 (AMD EPYC 9V74) in the same Cloud
instance. The times below measure each traversal and omit setup.

| b | Primary CRT leaves | Primary seconds | Independent CRT leaves | Independent seconds | Unresolved in either run |
|---:|---:|---:|---:|---:|---:|
| 116 | 30,500,415 | 4.12 | 43,342,695 | 4.89 | 0 |
| 117 | 25,389,056 | 5.95 | 36,270,080 | 6.86 | 0 |
| 118 | 20,945,925 | 8.88 | 30,085,965 | 10.24 | 0 |
| 119 | 17,107,200 | 13.96 | 24,710,400 | 18.31 | 0 |
| 120 | 13,813,019 | 25.72 | 20,067,971 | 25.35 | 0 |

The [primary run](primary.txt) and [independent run](independent.txt) each
exited 0. The [cap-467 pilot](pilot-467.txt) exited 1 at the documented
survivor. The [original reproduction log](reproduce.txt) contains the tests
and another full traversal with each implementation through 2^121.

### Extension from 2^121 to 2^128

A 200,000-leaf pilot with the seven-modulus primary wheel projected traversal
times of about 35 seconds in band 121, 53 seconds in band 124 and 114 seconds
in band 127. Both production passes used primes through 2000 and ran
concurrently on the same two-CPU Cloud allocation. The compiler and hardware
were the same as for the original runs.

The [extension tests](tests-128.txt) passed all four checks, including the
old cap-467 negative control, scalar comparisons at the endpoints, and the
full-band 2^128 rounding check. A 1,000-leaf primary pilot in band 127 also
completed without diagnostics under GCC's undefined-behavior sanitizer.

| b | Primary CRT leaves | Primary seconds | Independent CRT leaves | Independent seconds | Unresolved in either run |
|---:|---:|---:|---:|---:|---:|
| 121 | 638,426,880 | 40.36 | 933,085,440 | 43.21 | 0 |
| 122 | 492,361,497 | 36.28 | 724,061,025 | 43.04 | 0 |
| 123 | 372,736,000 | 44.33 | 551,649,280 | 49.63 | 0 |
| 124 | 275,900,625 | 50.93 | 411,035,625 | 60.74 | 0 |
| 125 | 198,567,936 | 65.33 | 297,851,904 | 74.85 | 0 |
| 126 | 137,789,665 | 92.15 | 208,150,345 | 108.01 | 0 |
| 127 | 90,934,272 | 115.92 | 138,378,240 | 117.84 | 0 |

Both the [primary extension](primary-128.txt) and the [independent extension](independent-128.txt)
exited 0. The log audit accepted all twelve bands across the original and
extension runs. The updated reproduction script also exited 0 when run for
band 116 as a smoke test of the range arguments and both executable steps.
