# Lean verification of two lower bounds

Run from the repository root with the pinned Lean 4.30.0 toolchain and Mathlib dependencies.

```
lake env python research/replay.py SixDirect EighteenLower SixProjected
```

The script builds in a temporary directory with one Lean thread and runs leanchecker. Allow several minutes for the six-prime search. The rows are read at elaboration time by `include_str`. There are no generated proof files to download.

## Universal sets for genuine six-prime covers

[SixDirect.lean](six-covers/SixDirect.lean) proves `ModularCovers.Six.eighteen_le`. For every set of primes meeting every genuine six-prime cover, its extended cardinality is at least 18. In particular the prediction 15 fails. The argument uses only the 1,801 original numerical rows. The stronger result 22 and the classification of 17 minimizers still depend on the [separate computation](six-covers/classification.md).

* [SixRows.lean](six-covers/SixRows.lean) checks the base, prime list, distinctness, proper divisibility at every exponent and six pairwise coprime products of differences. A list covering all exponents must supply a divisor greater than one for each product. The divisors are distinct, so no list of fewer than six can cover, even if its entries are allowed to be composite.
* [TransversalSearch.lean](six-covers/TransversalSearch.lean) proves a generic branching algorithm sound for arbitrary finite lists of edges. A packing step removes all edges intersecting a chosen edge. A proposed hitting set loses at most one necessary element per step because the residual edges avoid that entire edge. The search branches on inclusion or exclusion and fails closed if its depth budget runs out. The vertex choice affects runtime only.
* The conclusion uses two native evaluation axioms, one for the row checks and one for the finite search. Kernel replay verifies the reasoning around these calls and does not turn them into kernel reductions.

## Minimum number of test exponents

[EighteenLower.lean](uniform-tests/EighteenLower.lean) proves `ModularCovers.TestBound.eighteen_le`. Every fixed finite set of exponents sufficient for all bases and sets of at most three primes has size at least 18. The Boolean parameter chooses weak or proper divisibility. The proof allows any exponents, including redundant indices below 2. The matching upper bound and endpoint tradeoff are [computer-assisted](uniform-tests/README.md).

Each of 18 explicit bases with its own list of primes fails at a specified index. For any two examples, every exponent at least 2 succeeds for at least one of them. Each sufficient test must therefore contain a different failure for each example. The proof checks all 153 pairs by kernel reduction. Its only reported axioms are propext, Classical.choice and Quot.sound.

## Shared periodic argument

[PeriodicSlots.lean](modular-covers/PeriodicSlots.lean) treats a slot as its own residue and modulus. Two slots may use different bases at the same modulus. A verified period gives the complete list of possible inner powers beyond a checked prefix. If every slot misses a later index, that index determines one bad residue per slot. These residues must agree pairwise modulo the gcd of their periods. The checker rules out every such branch. It needs only necessity of the compatibility conditions, so no construction of simultaneous CRT solutions is involved.

## Anchor replacement and projection

A separate clean 14-module replay passed for SixProjected. The general [pattern](modular-covers/AnchorPattern.lean), [lifting](six-covers/AnchorLift.lean) and [replacement](six-covers/SixReplacement.lean) lemmas use only standard axioms. Given a uniform bound on primes that can serve two separating indices, preserve the original base at every prime through that bound. Choose a new anchor above both that bound and the proposed finite universal set. No new common divisor can then spoil separation.

[SixProjected.lean](six-covers/SixProjected.lean) proves every bounded universal set meets the 1,801 projected edges. It removes the anchor in 1,457 rows. Its two native checks are the original numerical rows and the projection data, including 4,914 integer identities for 87 pairs. Each pair uses the same verified pool of 313 primes through 20,593. Reproduce the certificate from the repository root with `python -B research/six-covers/generate_joint.py`. The eight extra CRT rows and the larger hitting-set search are separate from this theorem.
