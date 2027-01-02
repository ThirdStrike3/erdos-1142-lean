# Lean verification of the six-prime classification and optimal triple tests

Run from the repository root with the pinned Lean 4.30.0 toolchain and Mathlib dependencies.

```
lake env python research/replay.py SixOptimal EndpointSecond
```

Both six-prime minimizer equivalences and the triple-test theorems use only `propext`, `Classical.choice` and `Quot.sound`. See the [final reports](CUT_KERNEL.txt). The six-prime checks were replayed incrementally in batches, with compiled imports reused. The [triple replay](TRIPLE_KERNEL.txt) started in an empty build directory.

The command above builds 60 project modules, 47 for SixOptimal alone. Allow several hours and several GB of memory. It creates a temporary directory, elaborates the Lean modules with one thread and runs leanchecker. The generator scripts supply data. The kernel checks the mathematical requirements on the data, including completeness of the searches. All certificates are included. The [34-module replay](LEAN_REPLAY.txt) at 25eeb76 describes an older proof.

## Universal sets for genuine six-prime covers

[SixDirect.lean](six-covers/SixDirect.lean) proves `ModularCovers.Six.eighteen_le`. For every set of primes meeting every genuine six-prime cover, its extended cardinality is at least 18. In particular the prediction 15 fails. This historical check uses only the 1,801 original numerical rows. It is separate from the classification build. [SixUniversal.lean](six-covers/SixUniversal.lean) supplies the shared definition. The full lower bound below uses the strengthened family.

* [SixRows.lean](six-covers/SixRows.lean) checks the base, prime list, distinctness, proper divisibility at every exponent and six pairwise coprime products of differences. A list covering all exponents must supply a divisor greater than one for each product. The divisors are distinct, so no list of fewer than six can cover, even if its entries are allowed to be composite.
* [TransversalSearch.lean](six-covers/TransversalSearch.lean) proves a generic branching algorithm sound for arbitrary finite lists of edges. A packing step removes all edges intersecting a chosen edge. A proposed hitting set loses at most one necessary element per step because the residual edges avoid that entire edge. The search branches on inclusion or exclusion and fails closed if its depth budget runs out. The vertex choice affects runtime only.
* Only the finite search uses native evaluation for this preliminary result. [FastRows.lean](six-covers/FastRows.lean) checks the rows in the kernel. Until the largest slot period, each 12-bit digit supplies a slot and an earlier exponent. The checker verifies the indices and congruence directly. For the tail it stores the power residues in a bitset and uses the periodic exclusion theorem. There are 61 groups of at most 30 rows.

## Full lower bound and exhaustive candidate list

[SixNecessary.lean](six-covers/SixNecessary.lean) proves `ModularCovers.Six.twenty_two_le` and `ModularCovers.Six.necessary`. Every universal set has at least 22 elements. Every universal set of cardinality at most 22 equals a row in [sets.txt](six-covers/sets.txt). The kernel checks that the file gives 17 distinct sets, each containing 22 distinct primes. The converse is proved separately below.

[SixSearch.lean](six-covers/SixSearch.lean) proves the classification of hitting sets on all 1,809 edges by kernel reduction. To regenerate the packed proof and compare it with the checked input, run `python -B research/six-covers/generate_cuts.py`. The default command leaves the file unchanged.

* [CutSound.lean](six-covers/CutSound.lean) proves the checker sound. A state records a remaining budget, primes already chosen and primes excluded. Each binary split checks both choices for one prime. A terminal state either contains a listed answer, has an edge with no available vertex, or has a packing of residual edges larger than the remaining budget. An edge can enter the packing only if no chosen vertex meets it and all its overlaps with earlier edges are excluded.
* [CutPages.lean](six-covers/CutPages.lean) checks the packed edge table against the actual family. The search proof has 5,022 entries in twelve layers. References to a previously proved state must match all three fields. The checker rejects an exhausted recursion limit. The generated tree has 1,070,421 binary splits, 1,070,405 packing or empty-edge leaves and 17 answer leaves. It uses 5,523,228 edge references. The separate Python classification counts nodes differently because it propagates forced choices in a loop.
* [CutCommand.lean](six-covers/CutCommand.lean) reads cuts.txt alongside the Lean source. It groups the data into pages with at most 32 entries each. Each page carries a proof checked by kernel reduction. The last entry establishes the initial state with budget 22 and no prior decisions.

* [SampleBounds.lean](six-covers/SampleBounds.lean) proves an interpolation criterion. Suppose a monic integer factor h divides both trinomials. Then h(0) is 1 or −1, and h(b) is congruent to h(0) modulo b. If the gcd of their values is below b−1, then |h(b)−h(0)| < b, so h(b) = h(0). With more such inputs than the degree of the smaller trinomial, h is constant. Gauss’s lemma excludes any common nonconstant factor over the rationals. Every common prime therefore divides a nonzero integer resultant.
* [SpecialPairs.lean](six-covers/SpecialPairs.lean) checks this inequality at 55 successive integers starting at 2^24 for each of the 14,036 pairs of trinomials from indices 2, 3, 6, 18, 54, 162. The smaller degree is at most 54. A finite maximum of absolute resultants enlarged to at least 2^2048 suffices for CRT. The proof never computes that maximum. This replaces the earlier native polynomial elimination in the classification.
* [SixExtra.lean](six-covers/SixExtra.lean) reads the eight residue rows as a literal Lean list. The kernel checks the prime and residue conditions, separation and periodic coverage by reduction. The proof then uses CRT to impose zero at all other primes through the bound. No enumeration of those primes is required. Anchor replacement now supplies a genuine six-prime cover avoiding any proposed finite transversal disjoint from a row.

## Sufficiency and both classifications

[SixOptimal.lean](six-covers/SixOptimal.lean) proves that each row meets **every** cover by at most six distinct primes. In namespace `ModularCovers.Six`, `all_meet` is this upper bound and `attained` gives a set of size 22. The two equivalences `minimum_universal_iff` and `minimum_strong_iff` classify the minimizers for genuine six-prime covers and for all covers with at most six primes respectively. The theorem `exact_list` identifies the finite family and `seventeen` counts it using only standard axioms.

1. Every row contains 3 and 7. A hypothetical avoiding cover must use a prime above 7 at index 2. The anchor pattern limits which other indices that prime can serve.
2. [PlanSound.lean](six-covers/PlanSound.lean) verifies reusable obstructions. A state consists of required test indices, primes excluded from further use and a set of possible targets. It also has a budget n. A state rules out another with at least as many requirements, at least as many exclusions and a subset of those targets, for the same budget. Pick n+1 required indices. Some prime covers two of them. For each possible common root, check exclusion, a direct miss for the final slot, or a reference to a verified state with one fewer slot.
3. [SixJoint.lean](six-covers/SixJoint.lean) checks completeness of the common-root tables in 39 groups by kernel reduction. The same two polynomial identities used for triples resolve 13,626 prime cases directly. For the other 2,299 cases, the checker scans 18,104 residues altogether, with largest exceptional prime 373. The 115 index pairs involve 11,541 inner-exponent pairs. Run `python -B research/six-covers/generate_upper.py` to compare the stored certificate with a fresh generation. Lean checks the data independently.
4. [PlanMisses.lean](six-covers/PlanMisses.lean) checks the claimed misses for the common roots. Codes 181 through 188 represent 351, 477, 697, 897, 924, 2856, 6732 and 20475. Unchecked indices may always be served in this relaxation. The generator forgets the identities of primes above 599 and lets them serve every index above 90.
5. [PlanFirst.lean](six-covers/PlanFirst.lean), [PlanSecond.lean](six-covers/PlanSecond.lean) and [SixFinite.lean](six-covers/SixFinite.lean) check 926, 1065, 161, 10 and 1 states at successive budgets from one through five. A 12-bit entry selects a previously verified state for a root. Reproduce misses.txt and plans.txt with `python -B research/six-covers/generate_plans.py`. The resulting upper theorem uses only standard axioms. The lower search also uses only standard axioms. See the [upper replay](PLAN_KERNEL.txt), [row replay](ROWS_KERNEL.txt), [projection replay](PROJECTION_KERNEL.txt) and [root-table replay](SIX_KERNEL.txt). The [Python proof](six-covers/classification.md) remains independent.

## Minimum number of test exponents

[EighteenLower.lean](uniform-tests/EighteenLower.lean) proves `ModularCovers.TestBound.eighteen_le`. Every fixed finite set of exponents sufficient for all bases and sets of at most three primes has size at least 18. The Boolean parameter chooses weak or proper divisibility. The proof allows any exponents, including redundant indices below 2. The matching upper bound is also formalized. The [endpoint tradeoff](uniform-tests/endpoints.md) is formalized for every budget.

Each of 18 explicit bases with its own list of primes fails at a specified index. For any two examples, every exponent at least 2 succeeds for at least one of them. Each sufficient test must therefore contain a different failure for each example. The proof checks all 153 pairs by kernel reduction. Its only reported axioms are propext, Classical.choice and Quot.sound.

[EighteenOptimal.lean](uniform-tests/EighteenOptimal.lean) proves `ModularCovers.TestBound.optimal` for both service conventions. The sufficient set is {2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 18, 21, 30, 33, 78, 99, 13833, 1876875}. Both directions use only standard Lean axioms. See the [clean 26-module replay](TRIPLE_KERNEL.txt). To verify just the triple results from a clean build, run `lake env python research/replay.py EndpointSecond`.

* [TripleJoint.lean](uniform-tests/TripleJoint.lean) verifies integer identities, the prime lists and all possible residue pairs for each of 14 joint tests. The kernel also checks that the compact list of keys and roots used for branching agrees with the certificate tables. Run `python -B research/uniform-tests/generate_triple.py` to check the supplied data.
* [TripleCases.lean](uniform-tests/TripleCases.lean) checks the finite cases by kernel reduction. The probe for a large exponent can conservatively accept a hit when no period was verified. Only a proved miss can reject a case. For surviving cases the periodic argument must establish coverage at every exponent from 10 onward.
* [TripleProof.lean](uniform-tests/TripleProof.lean) connects those checks to any three primes. A second prime must handle two of three anchor misses. If the first two primes leave any relevant gap, the remaining prime must handle two specified misses. All primes relied on after 9 have already divided a difference through 9. Strict growth then makes any later witness proper. Exponent 8 follows directly from the anchor.

## Sharp cutoff and shorter endpoints

[TripleCutoff.lean](uniform-tests/TripleCutoff.lean) proves `cutoff_iff`. For either service convention, testing all indices from 2 through N suffices for every set of at most three primes precisely when N ≥ 4125. The theorem `endpoint` uses only standard axioms. It applies [SharpTriple.lean](uniform-tests/SharpTriple.lean) at base 27730 to force at least one test ≥ 4125 in **any** sufficient set.

The upper proof uses the 20-element subset ending at 4125. Theorems `nineteen` and `twenty` share the same joint tables. Their finite branches are checked by kernel reduction. The 19-element set ends at 27405. [EndpointOptimal.lean](uniform-tests/EndpointOptimal.lean) proves the full budget versus endpoint equivalence. Both directions and all three constructions use only standard axioms. The [short proof](uniform-tests/endpoints.md) uses eleven auxiliary triples and small lists of odd multiples. The original [Python scan](uniform-tests/minimum.py) remains available for comparison.

The [earlier branch replay](BRANCH_REPLAY.txt) records the single native dependency that remained at 1e3eefc. The [first incremental replay log at 75b8872](ENDPOINT_REPLAY.txt) covers the original endpoint bounds and the six-prime reduction. [EndpointSecond.lean](uniform-tests/EndpointSecond.lean) also proves the sharp second-largest exponents when the largest exponent is minimized first. All three equivalences use only standard axioms. The lower proofs in EndpointRigidity and EndpointTwenty use only standard axioms.

## Checking common roots by two polynomial identities

[LinearRoots.lean](modular-covers/LinearRoots.lean) checks certificates for each choice of outer and inner exponents. Let f and g be the two trinomials. The supplied integer polynomials give

```
u f + v g = C
w f + z g = A + B X
```

The kernel checks both identities coefficient by coefficient using [FourBezout.lean](four-covers/FourBezout.lean). It checks that C divides the sixteenth power of the product of a supplied list of primes and checks primality by trial division through the square root. Thus every common root modulo a prime must occur at a listed prime p. The exponent 16 is only a divisibility check on the supplied data.

If p does not divide B, a listed residue x with A + B x divisible by p is the only possible common root. Subtract the two linear congruences and cancel B modulo p. If this certificate is unavailable, the checker tests all p residues for this particular pair of trinomials. In either case extra entries in the root list are harmless because the subsequent proof must handle them too.

For the 14 triple tables, the 459 inner pairs give 498 prime cases resolved by a linear congruence and 101 exceptional cases requiring only 549 residue tests in total. The largest exceptional prime is 59. The generator and the Lean elaborator supply data. No claim of completeness relies on trusting the parser, generator or native evaluation.

## Shared periodic argument

[PeriodicSlots.lean](modular-covers/PeriodicSlots.lean) treats a slot as its own residue and modulus. Two slots may use different bases at the same modulus. A verified period gives the complete list of possible inner powers beyond a checked prefix. If every slot misses a later index, that index determines one bad residue per slot. These residues must agree pairwise modulo the gcd of their periods. The checker rules out every such branch. It needs only necessity of the compatibility conditions, so no construction of simultaneous CRT solutions is involved.

## Anchor replacement and projection

A separate clean 14-module replay passed for SixProjected. The general [pattern](modular-covers/AnchorPattern.lean), [lifting](six-covers/AnchorLift.lean) and [replacement](six-covers/SixReplacement.lean) lemmas use only standard axioms. Given a uniform bound on primes that can serve two separating indices, preserve the original base at every prime through that bound. Choose a new anchor above both that bound and the proposed finite universal set. No new common divisor can then spoil separation.

[SixProjected.lean](six-covers/SixProjected.lean) proves every bounded universal set meets the 1,801 projected edges. It removes the anchor in 1,457 rows. This theorem now uses only standard Lean axioms. The kernel checks 72 distinct lists of indices and verifies their use by the rows. [ProjectionBounds.lean](six-covers/ProjectionBounds.lean) checks 4,914 integer identities for 87 pairs. Every common prime divides a nonzero constant of absolute value at most 65,536. The replacement argument needs only a finite bound, so the prime list in the first line of joint.txt is unused. Reproduce the certificate from the repository root with `python -B research/six-covers/generate_joint.py`. The eight extra CRT rows and the larger hitting-set search are separate from this theorem.
