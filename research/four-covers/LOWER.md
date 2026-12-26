# Lean proof of the four-prime lower bound

With the repository's pinned Lean 4.30.0 and mathlib dependencies available,
run this from the repository root.

```sh
bash research/four-covers/verify_lower.sh
```

The script regenerates the certificate source from [witnesses.txt](witnesses.txt)
and compares every byte. It builds the companion modules PowerRelations and
ModularCovers and the three modules below into a fresh temporary directory,
checks the three printed axiom lists and kernel-replays all five modules.
The new proofs use only propext, Classical.choice and Quot.sound.

## Statements in ModularCovers.Four

* [FourCertificate.lean](FourCertificate.lean) defines `Genuine b ps` with
  four distinct primes covering b ≥ 2. Every list of primes covering the
  same base must have length at least four. In particular this excludes
  smaller covers using primes outside ps. `Universal S` requires S to
  consist of primes and meet every such cover at every base.
* [FourRows.lean](FourRows.lean) proves `all_rows`. For each of the 42
  lists it supplies a base and a proof of genuineness.
* [FourLower.lean](FourLower.lean) proves `six_le` for arbitrary universal
  sets using extended cardinality. The theorem `candidates` says every
  universal set of cardinality at most six equals {3,5,7,13,17,19} or
  {3,5,7,17,19,41}. Showing that these sets are universal requires a
  separate upper bound.

## Proof methods

A node represents all exponents r + t n for natural n, starting at r = 2
and t = 1. A split partitions n by its residue modulo a positive d. At
a leaf Lean checks a prime p from the list, a positive k below r, and
the congruences b^t = 1 and b^r + 1 = b^k modulo p. Properness follows
from b ≥ 3 and p < b for these rows. The [generator](generate_four.py)
uses multiplicative orders only to choose splits.

For each of the four separating exponents Lean computes the product of
the eligible differences. Six gcd checks prove pairwise coprimality.
Any cover must therefore supply four different divisors greater than one.
The proof bounds the length of the covering list by counting those divisors
in its finite set of entries.

The final search branches on each possible member of the first unhit row
and removes all rows hit by that member. If any row remains after six
choices, a set of size at most six cannot meet it. If all rows disappear,
the checker requires exactly six choices forming one of the two candidates.
The soundness proof uses the original set throughout, so no assumption
about its support is needed.
