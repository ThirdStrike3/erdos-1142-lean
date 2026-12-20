# Base 2 numerical exclusion through 2^135

The numerical interval is
**[83076749736557242056487941267521537, 43556142965880123323311949751266331066368]**.
It starts at $2^{116}+1$ and includes $2^{135}$. The three newest bands start
at $2^{132}+1 = 5444517870735015415413993718908291383297$. Combined with
the Lean result through $2^{118}$ at revision `6ba60705dfdcfd8d26104f2dbaf8424711fb016c`, the computations give the
following lists through $2^{135}$ for $n>2$.

| Convention | Terms |
|---|---|
| [A067526](https://oeis.org/A067526), every n − 2^k is prime or 1 | 3, 4, 5, 7, 9, 15, 21, 45, 75, 105 |
| [A039669](https://oeis.org/A039669), every n − 2^k is prime | 4, 7, 15, 21, 45, 75, 105 |

Both use positive exponents with 2^k < n. The search above 2^116 excludes the
relaxed convention directly, so it also excludes the strict one. The A039669
entry credits Max Alekseyev with an earlier exclusion below 2^120. The
extension here is a reproducible numerical result. The Lean
classification bound in that revision is 2^118. Values above 2^135 remain
outside this computation.

## Exact exclusions and coverage

For every prime q whose nonzero residues are all powers 2^e with 1 ≤ e < q,
a qualifying n above 2^(q−1) + q must be a multiple of q. Otherwise one of those
powers gives a positive difference divisible by q and strictly greater than q.
Both implementations derive the product independently. In these bands the
product through the band ending at $2^{130}$ is 501298473603407557935, over q = 3, 5, 11, 13, 19, 29, 37, 53, 59, 61,
67, 83, 101 and 107.

For each band (2^b, 2^(b+1)], write n = m i. The exact multiplier interval is
[⌊2^b/m⌋+1, ⌊2^(b+1)/m⌋+1). A filter for prime p discards an entire residue
class r of i if m r ≡ 2^e mod p and 2^e + p < m times the first multiplier.
This strict inequality supplies a proper divisor for every discarded candidate.
The programs use e from 1 through b, which suffices for an exclusion.
They use exact integer arithmetic for all endpoints, powers, residue tests
and divisor checks. The primary uses GMP integers for the original coordinates,
power bounds and direct difference witnesses, and checks that the quotient
endpoints fit in 64 bits before converting them. It constructs the modular
witnesses by doubling and modular inversion. The independent Python planner
uses arbitrary-precision integers and computes the forbidden classes with
modular exponentiation. Its C++ consumer receives only multiplier coordinates
and CRT terms. Both traversals check the stride, progression rounding and
the leaf and word count bounds before enumeration.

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
| 128 | 678801921088924311 | 1357603842177848621 |
| 129 | 1357603842177848621 | 2715207684355697241 |
| 130 | 20726776216455705 | 41453552432911409 |
| 131 | 41453552432911409 | 82907104865822817 |
| 132 | 82907104865822817 | 165814209731645634 |
| 133 | 165814209731645634 | 331628419463291267 |
| 134 | 331628419463291267 | 663256838926582533 |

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
C++20 compiler on a platform with 64-bit unsigned long, GMP development headers
and libraries (such as `libgmp-dev` on Debian), and Python 3.8 or later.
The script stops on a pipeline failure or unresolved candidate and runs both
complete enumerations. To run just the three newest bands, use
`BASE2_NATIVE=1 bash verification/base2/reproduce.sh 132 134` on a host with
AVX-512. The same command without `BASE2_NATIVE=1` uses the scalar primary
loop. The optional arguments accept any pair of inclusive band indices from
116 to 134. The script uses temporary binaries and `CXX` selects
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
exited 0. The log audit accepted all twelve bands through 2^128. The updated reproduction script also exited 0 when run for
band 116 as a smoke test of the range arguments and both executable steps.

### Extension from 2^128 to 2^129

Both passes used the existing seven-modulus wheels and primes through 2000.
The [new tests](tests-129.txt) retain the original cap-467 negative control,
compare both traversals with scalar searches near both ends of band 128, and
check exact rounding at 2^128 and 2^129. A targeted check verifies that both
filter builders use exponent 128 to exclude residue 82 of the multiplier
modulo 131. At the first multiplier in that class the exact witness is

```text
340282366920938502442713964938944418780 − 2^128 = 131 × 297552208835932642804.
```

The tests also exercise the primary's quotient overflow check and the
independent consumer's oversized endpoint, stride and word-rounding guards.

The final `reproduce.sh 128 128` run exited 0. The [primary log](primary-129.txt)
records 55,665,225 CRT leaves in 187.28 seconds. The [independent log](independent-129.txt)
records 85,353,345 leaves. Both runs leave zero candidates, and their counters
match the initial concurrent runs. The saved-log audit accepts all thirteen bands.


### Faster packed-word traversal

On AVX-512F, the primary traversal intersects eight consecutive words at
once. It tests whether the first four filters clear the batch before reading
the other six masks. The last word still uses the scalar clip. On other
machines the build uses the scalar path for every word. Select the native
build with `BASE2_NATIVE=1 bash verification/base2/reproduce.sh`. To compare
against the scalar loop on the same host and compiler flags, compile
`search.cpp` with `-march=native -DSCALAR_MASKS`.

On the same AMD EPYC 9V74 instance with GCC 14.2.0, 250,000-leaf samples
in bands 119, 124, 127, 128 and 129 agreed on the word counts and found no
survivors. The scalar/vector traversal times in seconds were 0.265/0.121,
0.057/0.029, 0.370/0.160, 0.756/0.314 and 1.481/0.629. Both loops completed
band 119 with zero survivors and identical counters. Those full traversals
took 29.01 and 13.32 seconds, respectively, while other searches shared the
machine. The bounded tests also include a 300,013-multiplier slice with a
two-modulus wheel that reaches the vector loop and preserves the known
cap-467 residual.

### Crossing the 131 threshold

In the band above $2^{130}$, the first multiple of the old forced product
lies $13{,}532{,}139{,}368{,}954{,}311{,}511$ above the lower endpoint.
There are no candidates through $2^{130}+131$, including equality. For
every remaining candidate the inequality $n>2^{130}+131$ is strict.
The 130 nonzero powers of 2 modulo 131 exhaust the nonzero residues, so
131 can be multiplied into the old product for the entire band. The primary wheel replaces 131
with 181, and the independent wheel uses 181 in place of its 131 column. Both
planners independently derive this reduction by recomputing the forced
product at one less than the first multiple. The new product is
$65{,}670{,}100{,}042{,}046{,}390{,}089{,}485$.

Run `python3 verification/base2/cost.py 129 138` to compare CRT leaf counts
and upper bounds on packed words for different wheel widths before building
tables. For the band ending at $2^{132}$, a seven-modulus wheel has
464,486,400 leaves and at most 8,360,755,200 packed words. An eight-modulus
wheel reduces the packed-word bound in the later bands before the next
forced-prime transition at $2^{138}+139$, but its added leaf overhead
outweighed the savings in the 100,000-leaf pilots. At the band ending
at $2^{138}$, the observed rates project roughly 171 seconds for seven
moduli and 232 seconds for eight. These are measurements of prefixes
and estimates for complete bands. The pilots establish no new endpoint.


### Extension from 2^129 to 2^131

Both runs visited every CRT leaf with no unresolved candidate. These
wall-clock traversal times include any contention from concurrent commands.

| b | Primary leaves | Primary seconds | Independent leaves | Independent seconds |
|---:|---:|---:|---:|---:|
| 129 | 29,920,000 | 77.52 | 46,240,000 | 188.54 |
| 130 | 606,379,851 | 68.55 | 944,824,419 | 72.49 |

Logs for band 129 are [primary](primary-130.txt) and
[independent](independent-130.txt). Logs for band 130 are
[primary](primary-131.txt) and [independent](independent-131.txt).
The [eight differential tests](tests-131.txt) cover both endpoints,
a long progression under the reduced prime cap, and the strict 131
threshold. The saved-log audit checks all fifteen bands.


### Extension from 2^131 to 2^132

Both traversals covered multiplier interval [41453552432911409,
82907104865822817), with the factor 131 included in the forced product.
The primary run visited 464,486,400 leaves in 80.87 s. The independent
run visited 729,907,200 leaves in 137.18 s. Both exited successfully
with zero unresolved candidates. The [primary log](primary-132.txt),
[independent log](independent-132.txt) and [tests](tests-132.txt) record
the run. The saved-log audit checks all sixteen bands.

### Extension from 2^132 to 2^135

Both traversals retain the forced product 65670100042046390089485 and
their seven-modulus wheels. The three half-open multiplier intervals
adjoin, beginning at the preceding stop of 82907104865822817. The final
exclusive stop, 663256838926582533, is below 2^60. GMP and Python handle
the full integer endpoints. The existing runtime checks enforce that the
CRT strides, sums, rounding and count products fit the machine integers
used during enumeration.

`python3 verification/base2/cost.py 132 134` gives primary packed-word
upper bounds of 12,191,425,645, 17,550,950,400 and 24,578,467,875 for the
seven-modulus wheel. The equivalent independent bounds are 17,118,970,505,
24,825,692,160 and 35,066,752,875. Primary million-leaf pilots in the
first and last bands took 0.63 and 0.91 seconds. A thin independent slice
of band 134 took 40.25 seconds for 289,807,875 leaves, each at a width of
at most one word. The prior full traversal provided a packed-word rate
estimate for the wider independent runs.

The [updated tests](tests-135.txt) cover scalar slices at both ends of every
new band, exact GMP and Python endpoint agreement, the unchanged overflow
rejection controls, and the cap-467 residual. They also check that exponent
134 changes the filter at residue 44 modulo 139 in both implementations.
The first multiplier in that residue class gives the exact witness

```text
21778071482940067567168508153677466991660 − 2^134 = 139 × 42485701678259311521284.
```

Both traversals completed every band with zero unresolved candidates. The
primary used GCC with `-O3 -march=native` and the independent C++ consumer
used GCC with `-O3`. The traversals ran concurrently and the timings include
contention with the test suite. The final log audit accepted all 19 bands
and all eight tests passed.

| b | Primary leaves | Primary seconds | Independent leaves | Independent seconds |
|---:|---:|---:|---:|---:|
| 132 | 348,326,447 | 218.41 | 552,224,855 | 371.64 |
| 133 | 254,361,600 | 226.92 | 406,978,560 | 313.04 |
| 134 | 179,404,875 | 202.79 | 289,807,875 | 391.53 |

The complete logs are [primary 133](primary-133.txt),
[primary 134](primary-134.txt), [primary 135](primary-135.txt),
[independent 133](independent-133.txt), [independent 134](independent-134.txt),
and [independent 135](independent-135.txt).
