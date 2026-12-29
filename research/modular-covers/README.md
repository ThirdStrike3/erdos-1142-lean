# Companion files for Small modular covers for prime differences from powers

The manuscript is in modular-covers.tex. Compile twice with pdflatex
to resolve cross-references. The code proves and checks results about
fixed prime covers. It does not change any finite Erdős #1142 bound.

## Version 8

[Archived v8](https://doi.org/10.5281/zenodo.25700474) · [Manuscript](small-modular-covers-proof.pdf) · [Five-prime certificates](../five-covers/)

Section 12 proves that the minimum universal set for genuine five-prime
covers is unique and has size ten. The [Lean proof](../five-covers/FiveOptimal.lean)
uses native evaluation for finite arithmetic and the transversal circuit.
Separate Python checks are included.
The earlier three-prime formalization is unchanged.

## Version 7

[Archived v7](https://zenodo.org/records/25494788) · [Correction to v6](ERRATUM.md) · [Lean proofs](CoverOptimalFamilies.lean)

The bound 23 concerns **three-prime covers** avoiding 5 and 7.
The four-prime cover at base 12725 explains the restriction.

For every prime q > 11 congruent to 1 modulo 6, `prescribed_optimal_prime`
constructs arbitrarily large bases with optimal triple {5, 11, q}.
The theorem `unbounded_optimal_prime` gives arbitrarily large such q.
The second theorem `unbounded_without_five` constructs arbitrarily
large q and, for each, arbitrarily large bases with optimal triple
{7, 13, q}. In both families, every cover using only primes at most
q contains the entire displayed triple. Hence the optimal triple
is unique up to ordering. This assertion concerns the constructed
bases. It makes no claim about triples using a larger prime.

The new module includes both CRT lifts, the order-six root, the
large cubic prime divisor and the common lemma `forced_three`.
See [the incremental replay](v7-families-replay.log) for the new
module and its local dependencies. The v6 log remains the record
of the previous 55-module replay. The updated `verify.sh` checks all
56 modules. For a partial cache also run

```sh
lake exe cache get Mathlib.NumberTheory.PrimesCongruentOne Mathlib.FieldTheory.Finite.Basic Mathlib.Data.Nat.ChineseRemainder
```

Run `python3 review_checks.py` in this directory for the independent
arithmetic checks and the four-prime example. No packages are required.

## Version 6

`CoverOptimalUniversal.lean` proves the full equivalence

```lean
theorem minimum_universal_iff (S : Set ℕ) :
    MinimumUniversal S ↔ S = {3,5,7} ∨ S = {5,7,17}
```

`Universal S` requires that every member is prime and that the set
meets each genuine cover by three distinct primes, in any order, at
every base at least two. `MinimumUniversal S` compares its extended
cardinality with that of every universal set. The theorem assumes
neither finiteness nor a size bound.

* `triple_meets_both` sorts the cover and applies
  `covers_without57_iff` only if it avoids 5 and 7. Every certified
  row then contains 3 and 17. This proves both sets universal even
  if the cover is allowed to be non-genuine.
* `Universal.three_le` chooses distinct elements from the disjoint
  covers at 266, 57 and 89. Comparison with {3,5,7} gives the other
  inequality for any minimum set.
* The covers at 66, 1304 and 127 follow from the seven, without-57
  and five tables respectively. The pair classification excludes
  every prime pair at each of the six bases. Only then does
  `six_witness_forcing` identify the sorted elements of a minimum set.
  The reverse implication combines universality with the lower bound.

Section 8 of the manuscript uses resultants for sufficiency and
Section 9 uses that result. Lean proves the Section 9 table by a
separate reduction before using it in Section 8. No universal-set
classification is assumed in that reduction.

The examples reject {5,7,41} at base 266 and show that {3,5,7,17}
is universal but fails minimality. Run `bash verify.sh /path/to/erdos-1142-lean`
for the current full check. See `v6-companion-replay.log` for the
independent checks, axiom reports and kernel replay.

## Version 5

[Preprint series on Zenodo](https://doi.org/10.5281/zenodo.25151255)

The full run in `v5-companion-replay.log` checks all 54 distinct
modules on Lean 4.30.0. It adds the six-intersection argument to
the 53 modules of version 4. Section 8 gives an explicit counterexample
for each witness deletion. The two universal sets are unchanged.

## Lean and numerical evidence

The supplied replay logs record the checks by stage. In an earlier
stage, CoverShared45, CoverThreeAnchors and CoverAnchorMinimal compiled
and replayed successfully. The theorem triple_meets_357 establishes
that every three-prime cover meets {3,5,7}. The last module checks
the covers at 57 and 89 and their two-prime exclusions. Together
with the previous verified cover at 266, these disjoint sets prove
that three primes are necessary in a universal set.

The version 4 theorem `covers_without57_iff` handles sorted distinct
prime triples avoiding 5 and 7, without assuming genuineness. Every
one of the twelve rows contains 3 and 17, so both proposed sets
meet even non-genuine triples. The independent resultant calculation
in `check_optimal_sets.py` provides a second route.

Here genuine means that **no** prime pair covers the same base.
Universal in the optimal-set theorem quantifies over all genuine
triples across bases at least two. Minimum means least cardinality.
`Covers` itself requires positive earlier exponents, congruence and a
strict proper divisor. Primality and distinctness are separate hypotheses.

`CoverWitnessForcing.lean` proves the finite necessity step for
an increasing triple. The six intersection hypotheses force 3 or
17, then 7, then 5. The printed axioms and isolated kernel replay
are in `forcing-replay.log`. Version 6 supplies the six intersections
and both directions of the minimum-cardinality theorem.
The Python check also removes each row in turn
and enumerates additional triples within the union of all six rows.
The paper gives one counterexample per deletion.

## Reproduce

Use the repository root with Lean 4.30.0 and the Mathlib revision in
`lake-manifest.json`. Build the companion imports from that root first
if they are absent from the cache.

```sh
lake build Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.ModEq Mathlib.Data.Int.Basic \
  Mathlib.Data.Set.Card Mathlib.Data.Finset.Sort \
  Mathlib.Tactic.Ring Mathlib.Tactic.NormNum.Prime Mathlib.RingTheory.Polynomial.Resultant.Basic
```

Run the following commands from the companion directory.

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
rows and does not certify completeness on its own. Version 4 completed the Lean classification
for all branches.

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

The archived run replays 52 modules in `v4-companion-replay.log`
and the final classification in `v4-classification-replay.log`.
The latter also records the independent residual and table checks.
Use `generate_residual_roots.py rows` for the root data and
`generate_residual_roots.py j k` for each exponent-33 certificate.
Pass `without57` to `generate_seven_anchor_roots.py` and
`generate_seven_covers.py` for the final branch.
