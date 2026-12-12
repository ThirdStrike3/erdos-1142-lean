# A Lean proof for OEIS A067526 through 2^116

`Erdos1142.classification116` gives both lists through **2^116 inclusive**. The extension uses checked CRT progression splits and strided masks, described in the [research log](RESEARCH_LOG.md). Run `python3 generate_progression.py` to regenerate the extension and `python3 verify.py --replay` to check every local module. The CRT certificates use band-specific filter prefixes, and the older segmented certificates check only the filters needed for each block. The older certificates for (2^108, 2^109] and (2^114, 2^115] use CRT plans with fewer terminal checks.

The extension uses the repository's Lean 4.30.0 and Mathlib pins. `verify.py` defaults to one Lean worker to fit the Cloud memory limit. Fetching the optional binary cache for `Mathlib.Data.Nat.Prime.Basic` and `Mathlib.Data.Nat.ModEq` can shorten a clean build. If the cache is unavailable, Lake can build the pinned dependencies from source.

## Compact certificates

Across all 90 Lean modules, the source now occupies 1,596,682 bytes, down 38.3% from the audited release. The bound remains unchanged. The earlier replay logs below refer to their named releases.

For each segmented or CRT filter, Lean verifies an inverse of the multiplier modulo the filter prime. It reconstructs the forbidden residues by setting the bit at $m^{-1}2^k \bmod p$ for each permitted exponent. The union of these bits and the supplied mask must cover all residues. The strict threshold is checked independently. This replaces the packed exponent field in each filter, including its duplicate in the strided tile table.

The six segmented certificates rank filters by the fraction of residues retained, skip ineffective rows and use each block's first empty prefix. A single kernel decision covers up to eight full blocks. A separate decision checks the final partial block. The 39 later bands retain their audited CRT splits and terminal prefixes.

## Classification through 2^77

**There are no further terms between 106 and 151,115,727,451,828,646,838,272 inclusive.** The Lean 4 theorem [`Erdos1142.classification77`](Proof.lean) gives both complete lists through this endpoint.

For an integer $n>2$, consider every difference $n-2^k$ with $k$ a positive integer and $2^k<n$.

| Condition on every difference | All qualifying integers through $2^{77}$ |
| --- | --- |
| [OEIS A067526](https://oeis.org/A067526) allows a prime or 1 | 3, 4, 5, 7, 9, 15, 21, 45, 75, 105 |
| [Erdős problem 1142](https://www.erdosproblems.com/1142) requires a prime | 4, 7, 15, 21, 45, 75, 105 |

The theorem `exact_relation` proves that the definitions differ only at 3, 5 and 9, without an upper bound. The existence of a further term above $2^{116}$ remains outside this proof.

## Verify the result

Install [Lean via elan](https://lean-lang.org/install/) and Git. The project pins Lean 4.30.0 and Mathlib v4.30.0. From a fresh checkout, run

```sh
git clone --branch proof-2p116 https://github.com/ThirdStrike3/erdos-1142-lean.git
cd erdos-1142-lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic
lake build
lake env leanchecker -v Sieve Certificate Segment Certificate52 Certificate53 Certificate59 Certificate61 Extension64 Certificate66 Certificate77 Proof
```

The cache step speeds up compilation. The build checks the proofs and prints the axiom dependencies of the main theorems. The final command replays all eleven local modules with Lean's kernel against their imports. The reported dependencies for `exclusion77`, `strict_exclusion77` and `classification77` are `propext`, `Classical.choice` and `Quot.sound`.

For the additional search tests, use Python 3.10 or newer with the standard library. Run `python3 verify.py --replay` to test all certificates, build and replay. On Windows use `python` in place of `python3`. Python is optional for checking the committed Lean proofs.

## How the proof works

1. **Reject a difference with a proper divisor.** If $p>1$, $n>2^k+p$ and $n$ agrees with $2^k$ modulo $p$, then $n-2^k$ is a multiple of $p$ greater than $p$. The strict inequality matters. For instance, $7-4=3$ is prime.
2. **Force divisibility.** When powers of 2 cover every nonzero residue modulo a prime $q$ by exponent $q-1$, a qualifying $n>2^{q-1}+q$ must be divisible by $q$. [Sieve.lean](Sieve.lean) checks explicit exponents. [Certificate.lean](Certificate.lean) combines the forced factors and covers seven intervals below $2^{44}$.
3. **Check the remaining multipliers in blocks.** From $2^{44}$ through $2^{52}$, write $n=43{,}730{,}115i$. Each bit represents one possible multiplier. [Segment.lean](Segment.lean) proves that translating a periodic mask to a block preserves every valid candidate. [Certificate52.lean](Certificate52.lean) checks 31 filters across 49 adjoining blocks covering all 102,583,939 multipliers. Every final mask is zero.

4. **Bridge to the first new critical threshold.** The interval $(2^{52},2^{52}+53]$ contains no multiple of $43{,}730{,}115$. [Extension64.lean](Extension64.lean) proves this and combines all bands. Each threshold belongs to the preceding interval because the next prime is forced only above its threshold.
5. **Check the new bands.** The primes $53$, $59$ and $61$ give three successively larger forced products. The new certificates use the same segment checker at width $2^{21}$.

| Lower endpoint (exclusive) | Upper endpoint (inclusive) | Forced product | Blocks | Filters |
| --- | --- | ---: | ---: | ---: |
| $2^{52}+53$ | $2^{58}+59$ | 2,317,696,095 | 59 | 26 |
| $2^{58}+59$ | $2^{60}+61$ | 136,744,069,605 | 4 | 18 |
| $2^{60}+61$ | $2^{64}$ | 8,341,388,245,905 | 1 | 20 |

6. **Reach the next critical threshold.** From just above $2^{64}$ through $2^{66}+67$, the same product through 61 still applies. [Certificate66.lean](Certificate66.lean) checks 18 filters across four adjoining blocks using exponents through 63.

7. **Extend through $2^{77}$ inclusive.** Above $2^{66}+67$, [Certificate77.lean](Certificate77.lean) forces divisibility by 67 using a separate seven-bit witness table. Exponents 64, 65 and 66 cover residues 17, 34 and 1, respectively. The combined divisor is 558,873,012,475,635. Lean checks that the new band corresponds exactly to multiplier indices in [132,029, 270,393,675), then checks 34 filters through modulus 271 over 129 adjoining blocks of width at most $2^{21}$. The segment filters use exponents through 63.

The certificate computations use `decide +kernel`. Python searches for witnesses, and Lean checks that they suffice. Run `python3 generate.py`, `python3 generate52.py`, `python3 generate64.py`, `python3 generate66.py` and `python3 generate77.py` to regenerate the certificates, or `python3 -m unittest -v` to compare them without overwriting anything.

## Background and provenance

The critical-prime method follows [Uchiyama and Yorinaga, *Notes on a conjecture of P. Erdős*, pp. 129–140](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf). Earlier computations report larger bounds. This project makes no claim to a numerical record or a solution of the unbounded problem.

OpenAI Codex generated the Lean formalisation, search programs, tests and documentation under human direction. See the [research log](RESEARCH_LOG.md) for sources, failed attempts, checks and limitations.

## Release verification evidence

The Lean theorem `Erdos1142.classification116` establishes both finite classifications through 2^116 inclusive. The pinned Lean 4.30.0 and Mathlib build passed 17 tests and replayed all 72 local modules. Its axiom dependencies are propext, Classical.choice, and Quot.sound. The source includes deterministic generators and the complete replay log.

[Complete replay log](verification/erdos-116-replay.log)

## Optimized verification evidence

Both classifications still hold through 2^116 inclusive. Two older CRT certificates use fewer terminal checks. Isolated kernel replay of (2^108, 2^109] took 26.7 user CPU seconds, down from 80.7. The (2^114, 2^115] band took 289.3, compared with at least 1350.8 before it was stopped near the Cloud memory limit for the original. The pinned Lean 4.30.0 and Mathlib build passed 17 tests and replayed all 90 local modules. `Erdos1142.classification116` uses only propext, Classical.choice and Quot.sound.

[Complete replay log](verification/erdos-116-optimized-replay.log)

## Certificate audit verification evidence

Both classifications hold through 2^116 inclusive. The certificate audit replayed all 90 baseline modules. The updated generators use shorter filter prefixes across all 39 CRT bands and per-block prefixes in six segmented certificates. Total Lean source fell from 6,231,212 to 2,587,939 bytes. The pinned Lean 4.30.0 and Mathlib build passed 17 tests and replayed all 90 local modules. The classification's audited axioms are propext, Classical.choice and Quot.sound.

[Complete replay log](verification/tuning-replay.log)
