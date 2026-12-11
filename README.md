# A Lean proof for OEIS A067526 through 2^66 + 67

**There are no further terms between 106 and 73,786,976,294,838,206,531 inclusive.** The Lean 4 theorem [`Erdos1142.classification66`](Proof.lean) gives both complete lists through this endpoint.

For an integer $n>2$, consider every difference $n-2^k$ with $k$ a positive integer and $2^k<n$.

| Condition on every difference | All qualifying integers through $2^{66}+67$ |
| --- | --- |
| [OEIS A067526](https://oeis.org/A067526) allows a prime or 1 | 3, 4, 5, 7, 9, 15, 21, 45, 75, 105 |
| [Erdős problem 1142](https://www.erdosproblems.com/1142) requires a prime | 4, 7, 15, 21, 45, 75, 105 |

The theorem `exact_relation` proves that the definitions differ only at 3, 5 and 9, without an upper bound. The existence of a further term above $2^{66}+67$ remains outside this proof.

## Verify the result

Install [Lean via elan](https://lean-lang.org/install/) and Git. The project pins Lean 4.30.0 and Mathlib v4.30.0. From a fresh checkout, run

```sh
git clone https://github.com/ThirdStrike3/erdos-1142-lean.git
cd erdos-1142-lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic
lake build
lake env leanchecker -v Sieve Certificate Segment Certificate52 Certificate53 Certificate59 Certificate61 Extension64 Certificate66 Proof
```

The cache step speeds up compilation. The build checks the proofs and prints the axiom dependencies of the main theorems. The final command replays all ten local modules with Lean's kernel against their imports. The reported dependencies for `exclusion66`, `strict_exclusion66` and `classification66` are `propext`, `Classical.choice` and `Quot.sound`.

For the additional search tests, use Python 3.10 or newer with the standard library. Run `python3 verify.py --replay` to test all certificates, build and replay. On Windows use `python` in place of `python3`. Python is optional for checking the committed Lean proofs.

## How the proof works

1. **Reject a difference with a proper divisor.** If $p>1$, $n>2^k+p$ and $n$ agrees with $2^k$ modulo $p$, then $n-2^k$ is a multiple of $p$ greater than $p$. The strict inequality matters. For instance, $7-4=3$ is prime.
2. **Force divisibility.** When powers of 2 cover every nonzero residue modulo a prime $q$ by exponent $q-1$, a qualifying $n>2^{q-1}+q$ must be divisible by $q$. [Sieve.lean](Sieve.lean) checks explicit exponents. [Certificate.lean](Certificate.lean) combines the forced factors and covers seven intervals below $2^{44}$.
3. **Check the remaining multipliers in blocks.** From $2^{44}$ through $2^{52}$, write $n=43{,}730{,}115i$. Each bit represents one possible multiplier. [Segment.lean](Segment.lean) proves that translating a periodic mask to a block preserves every valid candidate. [Certificate52.lean](Certificate52.lean) checks 32 filters across 49 adjoining blocks covering all 102,583,939 multipliers. Every final mask is zero.

4. **Bridge to the first new critical threshold.** The interval $(2^{52},2^{52}+53]$ contains no multiple of $43{,}730{,}115$. [Extension64.lean](Extension64.lean) proves this and combines all bands. Each threshold belongs to the preceding interval because the next prime is forced only above its threshold.
5. **Check the new bands.** The primes $53$, $59$ and $61$ give three successively larger forced products. The new certificates use the same segment checker at width $2^{21}$.

| Lower endpoint (exclusive) | Upper endpoint (inclusive) | Forced product | Blocks | Filters |
| --- | --- | ---: | ---: | ---: |
| $2^{52}+53$ | $2^{58}+59$ | 2,317,696,095 | 59 | 32 |
| $2^{58}+59$ | $2^{60}+61$ | 136,744,069,605 | 4 | 29 |
| $2^{60}+61$ | $2^{64}$ | 8,341,388,245,905 | 1 | 30 |

6. **Reach the next critical threshold.** From just above $2^{64}$ through $2^{66}+67$, the same product through 61 still applies. [Certificate66.lean](Certificate66.lean) checks 25 filters across four adjoining blocks using exponents through 63.

The certificate computations use `decide +kernel`. Python searches for witnesses, and Lean checks that they suffice. Run `python3 generate.py`, `python3 generate52.py`, `python3 generate64.py` and `python3 generate66.py` to regenerate the certificates, or `python3 -m unittest -v` to compare them without overwriting anything.

## Background and provenance

The critical-prime method follows [Uchiyama and Yorinaga, *Notes on a conjecture of P. Erdős*, pp. 129–140](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf). Earlier computations report larger bounds. This project makes no claim to a numerical record or a solution of the unbounded problem.

OpenAI Codex generated the Lean formalisation, search programs, tests and documentation under human direction. See the [research log](RESEARCH_LOG.md) for sources, failed attempts, checks and limitations.
