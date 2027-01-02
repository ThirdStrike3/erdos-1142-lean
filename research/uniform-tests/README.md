# Uniform tests for modular covers

[Zenodo v1](https://doi.org/10.5281/zenodo.25770728) · [Review PDF and source archive](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/uniform-tests-v1) · [Revised manuscript source](uniform-tests.tex) · [Lean proof guide](../LEAN_LOWER.md)

The working revision combines the largest and second-largest exponent bounds in Theorem 15 and eliminates native evaluation from both six-prime classifications. The linked v1 archive is unchanged. Independent author review is pending. This is a separate follow-up to [version 8](https://zenodo.org/records/25700474). Compile with Tectonic or run pdfLaTeX twice. The general theorems are paper proofs. The [six-prime result](../six-covers/classification.md) and the sharp triple upper bound are computer-assisted.

## Exact first failures

Theorem 1 now computes all first failures for each size bound. Query the least missing exponent and discard inconsistent fixed residues. Each surviving query is realizable by avoiding the finitely many bad resultant primes when choosing the remaining slots. The maximum query is already sharp, since every constrained prime divides an earlier difference. For three slots the general implementation visits 1,818 states and recovers the same 26 first failures as the specialized argument. The largest prime fixed by the tree is 131479, whereas the sharp exponent bound is 4125.

## Reproduction

Run sequentially from the repository root with Python 3.10 or newer and assertions enabled.

```
python -B research/uniform-tests/generate_triple.py
python -B research/uniform-tests/tree.py
python -B research/uniform-tests/cutoff.py
python -B research/uniform-tests/spectrum.py
python -B research/uniform-tests/minimum.py
python -B research/uniform-tests/second.py
python -B research/uniform-tests/density.py
python -B research/uniform-tests/independent.py
python -B research/uniform-tests/examples.py
lake env python research/replay.py EndpointSecond
```

* The last exponent needed for any given set of at most one, two or three primes is respectively 3, 6 or 4125, uniformly in the base. The same bounds hold for weak divisibility. The cutoff script uses the five-cover resultant routines, with 38 + 125 + 37 completed triple tests. Base 27730 and primes 7, 23, 251 pass properly through 4124 and fail even weakly at 4125. The three-module Lean 4.30.0 replay proves this last example. Both theorems use only propext, Classical.choice and Quot.sound.
* The possible first failures form a set Q of size 26 for either convention. The spectrum script prints the first failure, base and primes for each example. It checks every late pattern above 99 and proves the finite checks for a unique smallest sufficient subset of Q. This subset has 21 members. Allowing arbitrary exponents improves this to 18, as detailed below.
* The density of bases admitting at most three primes is 406915131250481442/953024515562184065. Exactly three gives 621701412540928628/2859073546686552195. The first script for densities reads the earlier Lean residue tables and measures the union by two algorithms. The independent enumeration derives the conditions from the cutoff branches before comparing with the tables. It shares the partition routine. Both yield the same 134 minimal partial residue assignments. The least period for weak coverage is 2859073546686552195.
* The examples check the hypotheses for prescribing the least possible largest prime at sizes four, five and six. The progression argument is in the paper.

## Optimal tests with unrestricted exponents

For a given base and prime set of size at most three, test the following 16 exponents together with one row of the table.

2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 18, 21, 30, 33, 78, 99

| Total tests | Additional exponents | Smallest possible endpoint |
|---:|---|---:|
| 18 | 13833, 1876875 | 1876875 |
| 19 | 4125, 22737, 27405 | 27405 |
| 20 | 39, 1287, 1827, 4125 | 4125 |

These tests work for either weak or proper service. No fixed sufficient test has fewer than 18 exponents. The lower bound in [minimum.py](minimum.py) uses 18 examples with pairwise disjoint failure sets, checked through their full periodic tails. A separate scan of 16 triples gives the endpoint bounds. See Section 5 for the proof. The [Lean proof](../LEAN_LOWER.md) of the 18-test lower bound uses kernel reduction. The kernel checks both the joint-root certificates and the branches. The final triple-test theorems use only standard Lean axioms. [TripleCutoff.lean](TripleCutoff.lean) proves the sharp cutoff 4125 and verifies the 19- and 20-test constructions. Since v1, [EndpointOptimal.lean](EndpointOptimal.lean) proves the entire table. All endpoint lower bounds now use only standard Lean axioms. See the [short proof and reproduction commands](endpoints.md).

Minimizing the largest exponent first, the **least possible second-largest exponents** are 13833, 22737 and 1827 for budgets of 18, 19 and 20 respectively. [EndpointSecond.lean](EndpointSecond.lean) proves all three equivalences. For 20 tests with both optima, 39, 1287, 1827 and 4125 are all compulsory.

## Review of the earlier paper

The version 8 checks were rerun in a separate working copy, including the independent tests, the joint 6 and 18 obstruction, the residual seven cases, and the triple classification. The regenerated CSV data agreed byte for byte. The 416 cases split as 112 + 64 + 96 + 144. Preserve the correlations between the 17 and 23 residues when grouping rows. The old 4125 negative control is credited in the new draft. No mathematical error turned up in the checks performed. This is an internal review.

For an eventual math.NT submission, pin the companion files to the versioned archives, distinguish the archived Lean dependencies from the subsequent kernel reductions, and review both the attribution and the computational proof descriptions. The follow-up has a separate general theorem, density argument and six-prime classification. Keep its proof dependencies independent of any assumption about priority. The closest comparisons located were [Caldwell and Komatsu](https://math.colgate.edu/~integers/k36/k36.pdf) and [Granville and Pappalardi](https://arxiv.org/abs/2601.10296). Here a bounded inner exponent can be chosen afresh for each outer exponent. This comparison does not establish priority.

## Open questions

Determine the sharp test for four primes. Decide whether a transversal for all minimum weak covers must meet every genuine proper cover of the same size. The density result alone cannot rule out exceptional bases. Reduce the remaining native checks in the five-prime proof and the six-prime classification.
