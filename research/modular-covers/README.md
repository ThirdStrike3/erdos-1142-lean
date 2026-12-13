# Companion files for Small modular covers for prime differences from powers

The manuscript is in modular-covers.tex. Compile twice with pdflatex
to resolve cross-references. The code proves and checks results about
fixed prime covers. It does not change any finite Erdős #1142 bound.

## Lean and numerical evidence

The supplied replay logs record the checks by stage. In the latest
stage, CoverShared45, CoverThreeAnchors and CoverAnchorMinimal compiled
and replayed successfully. The theorem triple_meets_357 establishes
that every three-prime cover meets {3,5,7}. The last module checks
the covers at 57 and 89 and their two-prime exclusions. Together
with the previous verified cover at 266, these disjoint sets prove
that three primes are necessary in a universal set.

The classification of both optimal universal sets and the complete
classification of triples avoiding both 5 and 7 use exact standalone
computations. These latter two classifications have yet to be
formalized in Lean. Their certificates use the Python standard
library and cover the unbounded primes by deriving finite candidate
lists from nonzero resultants.

## Reproduce

Use a checkout of proof-2p118-compact at
d4a53a7ca537b9c8b98f991841ee1c2f2e909445 with Lean 4.30.0 and its pinned
Mathlib dependencies built. This bundle provides the following commands.

```sh
python3 check_optimal_sets.py
python3 check_avoiding_57.py
bash verify.sh /path/to/erdos-1142-lean
```

The first two commands are standalone. The last command builds and
replays all companion Lean modules and runs the numerical checks.
The bundled logs were produced by the equivalent per-stage runs.
The optional generator gen_sharp.py uses SymPy. The Lean replay
does not trust that generator.

[Published project and setup](https://github.com/ThirdStrike3/erdos-1142-lean/tree/proof-2p118-compact)

## Variable-prime construction

For every prime q > 11 with q congruent to 1 modulo 6, an infinite
progression of bases has unique optimal three-prime cover {5,11,q}.
No cover restricted to primes below q works on those bases. See the
unbounded construction in Section 10 for the Chinese remainder construction.
CoverUnbounded.lean verifies the cover and the obstructions once
the base congruences are supplied. The existence argument in the
manuscript uses the cyclic multiplicative group and the Chinese
remainder theorem. The independent test checks both order-six roots
for seven small sample primes.

## Complete classification of genuine three-prime covers

Version 2 gives all covers of size three at bases where no two-prime
cover works. The new certificate uses exact integer arithmetic with the
standard library. The first command regenerates the 64 finite residue
rows in the branch containing 7 and avoiding 5. The second independently
checks these rows over full periods, with properness and prime-removal
controls.

```sh
python3 classify_three_prime.py
python3 check_three_prime_residues.py
```

The argument and its arithmetic checks for completeness appear in the
Version 2 manuscript. The independent check verifies the listed finite
rows and does not certify completeness on its own. The branch containing 5 is now checked in Lean under the branch
hypotheses described below. The remaining three-prime cases use
standalone exact arithmetic.

## Joint witnesses at exponents 6 and 18

`CoverJointResultant.lean` proves that a common witness divisor
divides the resultant of the two witness polynomials. It uses the
integer polynomial Bézout identity in Mathlib and also exposes the
theorem for proper witnesses in the sense of `Covers`.

`CoverJoint6_18.lean` proves that a prime other than 2, 3, and 5
giving witnesses at both 6 and 18 lies in the explicit list of 24
candidate primes. Its 85 Bézout identities are checked over the
integers. They yield a shared nonzero multiple whose factorization
and factors' primality are checked in Lean. The exact-witness
interface in `CoverJointWitness.lean` discharges the exclusion of 2
by parity. Its branch theorem proves that 5 and the prime greater
than 7 witnessing exponent 2 both miss exponents 6 and 18. In a
three-prime cover the auxiliary prime must then supply both
witnesses. The theorem takes the auxiliary prime's exclusions of
3 and 5 as hypotheses.

Regenerate the source with `python3 generate_joint_6_18.py` (SymPy
1.14). The independent standard-library check
`python3 check_joint_6_18.py` computes the 85 Sylvester determinants
and includes candidate deletion and insertion controls. Neither
Python tool is needed to elaborate the Lean proofs. The companion
`verify.sh` runs the independent check and kernel-replays all three
new modules. The three modules described below check the further reduction
from 24 candidates to six by periodic coverage.

For a checkout with a partial Mathlib cache, fetch the additional
pinned dependency with
`lake exe cache get Mathlib.RingTheory.Polynomial.Resultant.Basic`.
If the cache is unavailable, run
`lake build +Mathlib.RingTheory.Polynomial.Resultant.Basic`
from the pinned Lean project before invoking the companion replay.

`joint-companion-replay.log` records the full 18-module replay.
`joint-resultant-replay.log` records the targeted replay after
making both polynomial degree arguments explicit.

## Six auxiliary primes for the branch containing 5

`CoverFiveProgression.lean` shows that 5 and the prime greater than
7 supplying exponent 2 miss every exponent congruent to 6 modulo
12. It proves a reusable period-lifting theorem that preserves
eligibility of the witness exponent.

`CoverFiveAuxiliary.lean` checks the finite exclusion and coverage
tables. It proves that exactly the six auxiliary primes
7, 11, 17, 19, 23 and 73 occur in the 22 allowed rows.
`CoverFiveBranch.lean` proves the equivalence between a row and a
cover under the stated branch hypotheses. These include a proper
witness at exponent 2 from a prime greater than 7, a base congruent
to 2 or 3 modulo 5, exclusion of the pair {5,7}, and an auxiliary
prime distinct from 3 and 5. The proof checks strict properness
even when the prime at exponent 2 exceeds the base.

Regenerate the finite Lean obligations with
`python3 generate_five_progression.py`. The standalone
`python3 check_five_progression.py` uses rolling modular powers
to replay a prefix and a full period for every candidate residue
and exercises the strict threshold and exponent eligibility controls.
Both Python scripts are separate from the kernel proof.

For Version 3, `v3-companion-replay.log` records the full 21-module
replay and the standalone regeneration and comparison of the 64-row CSV.

## Version 4 classification

`genuine_triple_classification` in `CoverGenuineClassification.lean`
is the equivalence for genuine covers by three distinct primes in
increasing order. The five branch now derives its hypotheses.
The seven branch certifies the exponent-33 residual roots and checks
the remaining CRT cases, including eight rejections at exponent 4125.
The branch avoiding both 5 and 7 certifies both prime triples and all
12 residue classes, with a separate genuineness criterion.

Run `bash verify.sh /path/to/erdos-1142-lean` for all 53 modules.
The archived run replays 52 modules in `v4-companion-replay.log`
and the final classification in `v4-classification-replay.log`.
The latter also records the independent residual and table checks.
Use `generate_residual_roots.py rows` for the root data and
`generate_residual_roots.py j k` for each exponent-33 certificate.
Pass `without57` to `generate_seven_anchor_roots.py` and
`generate_seven_covers.py` for the final branch.
