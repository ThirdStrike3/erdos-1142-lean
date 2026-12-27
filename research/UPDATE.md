# Verified research update · 27 December 2026

## Universal sets

For each m there is a finite bound B depending only on m. Every cover
with at most m primes contains a prime at most B, for every base.
[The Lean theorem](modular-covers/CoverFiniteUniversal.lean) actually
allows lists with repetitions. Restricting the initial segment to primes
gives a finite universal set for prime covers. The [proof note](finite-universal.md)
also gives a separate paper proof with B = 3^(2m). That explicit estimate
is outside the Lean proof.

For four primes, [minimum_universal_iff](four-covers/FourOptimal.lean)
establishes that exactly {3,5,7,13,17,19} and {3,5,7,17,19,41} attain
the minimum size of six. The lower bound uses 42 genuine covers at 40
bases. The upper proof works for every four-prime cover. In particular,
avoiding 3,5,7,17,19 forces **both** 13 and 41.

For five primes the [computational proof](five-covers/README.md)
establishes **τ(5) = 10**. The 95 genuine covers rule out size nine.
The set {3,5,7,11,13,17,19,23,41,59} meets every cover of size at most
five. The final 16 residue assignments fail at exponent 126. A further 50 rows give
[uniqueness](five-covers/unique.py). The [Lean proof](five-covers/FiveOptimal.lean)
now covers the upper bound, all witness arithmetic and uniqueness. It uses
native evaluation for finite checks. Independent Python checks remain available. [Manuscript v8](modular-covers/small-modular-covers-proof.pdf)
includes the result, which postdates the v3 code archive.

## Interval extensions

Each new Lean exclusion begins immediately after the earlier inclusive
classification and covers both conventions. No new terms were found here.

| Base | Previous endpoint | New inclusive endpoint | Numerical through | Lean source |
|---|---:|---:|---:|---|
| 2 | 2^118 | 332858182446942452135996847705955364 | 2^135 | [Band118Terms](../verification/lean-binary-119/Band118Terms.lean) |
| 3 | 3^45 | 3^45 + 2^61 | 3^52 | [excluded3](../verification/odd-extensions/NextOdd.lean) |
| 4 | 4^19 | 4^19 + 2^32 | 4^22 | [NextFour](../verification/higher/next4/NextFour.lean) |
| 5 | 5^20 | 5^20 + 2^40 | 5^21 | [excluded5](../verification/odd-extensions/NextOdd.lean) |

The base-four numerical extension uses [two sieves](../verification/higher/next4/README.md).
It leaves the strict and relaxed counts at 101 and 103 respectively.
The base-three and base-five extensions deliberately use powers only through
44 and 19, respectively. This keeps the sieve valid immediately after a power.
See the earlier [ternary](../verification/base3/) and [base-five](../verification/higher/)
computations for the larger numerical ranges. None of the interval results
establishes finiteness.

## Reproduction

From the repository root with Python 3.10+, Lean 4.30.0, the pinned
Mathlib and its compiled dependencies, run the following in sequence.

```sh
lake exe cache get Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.RingTheory.AdjoinRoot Mathlib.Data.Set.Card Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.ModEq
python3 -B research/check_update.py
lake env python3 -B research/replay.py
```

The replay script compiles the local imports in dependency order in
a temporary directory with one Lean worker. The [recorded runs](evidence/)
used four sequential groups with shared local dependencies. Each group
passed kernel replay. Counts overlap. This verification covers the new
theorems and their imports, not every historical target of the repository.
The original version 7 preprint remains a separate archive.
