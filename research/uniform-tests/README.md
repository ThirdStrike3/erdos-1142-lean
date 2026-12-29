# Uniform tests for modular covers

[Manuscript source](uniform-tests.tex) for author review. This is a separate follow-up to [version 8](https://zenodo.org/records/25700474). Compile with Tectonic or run pdfLaTeX twice. The general theorems are paper proofs. The [six-prime result](../six-covers/classification.md) and the sharp triple upper bound are computer-assisted.

## Reproduction

Run sequentially from the repository root with Python 3.10 or newer and assertions enabled.

```
python -B research/uniform-tests/cutoff.py
python -B research/uniform-tests/spectrum.py
python -B research/uniform-tests/density.py
python -B research/uniform-tests/independent.py
python -B research/uniform-tests/examples.py
lake env python research/replay.py SharpTriple
```

* The last exponent needed for any given set of at most one, two or three primes is respectively 3, 6 or 4125, uniformly in the base. The same bounds hold for weak divisibility. The cutoff script uses the five-cover resultant routines, with 38 + 125 + 37 completed triple tests. Base 27730 and primes 7, 23, 251 pass properly through 4124 and fail even weakly at 4125. The three-module Lean 4.30.0 replay proves this last example. Both theorems use only propext, Classical.choice and Quot.sound.
* The possible first failures form a set Q of size 26 for either convention. The spectrum script prints the first failure, base and primes for each example. It checks every late pattern above 99 and proves the finite checks for a unique smallest sufficient subset of Q. This subset has 21 members. Minimality among arbitrary tests remains open.
* The density of bases admitting at most three primes is 406915131250481442/953024515562184065. Exactly three gives 621701412540928628/2859073546686552195. The first script for densities reads the earlier Lean residue tables and measures the union by two algorithms. The independent enumeration derives the conditions from the cutoff branches before comparing with the tables. It shares the partition routine. Both yield the same 134 minimal partial residue assignments. The least period for weak coverage is 2859073546686552195.
* The examples check the hypotheses for prescribing the least possible largest prime at sizes four, five and six. The progression argument is in the paper.

## Review of the earlier paper

The version 8 checks were rerun in a separate working copy, including the independent tests, the joint 6 and 18 obstruction, the residual seven cases, and the triple classification. The regenerated CSV data agreed byte for byte. The 416 cases split as 112 + 64 + 96 + 144. Preserve the correlations between the 17 and 23 residues when grouping rows. The old 4125 negative control is credited in the new draft. No mathematical error turned up in the checks performed. This is an internal review.

For an eventual math.NT submission, pin the companion files to the versioned archives, distinguish the archived Lean dependencies from the subsequent kernel reductions, and review both the attribution and the computational proof descriptions. The follow-up has a separate general theorem, density argument and six-prime classification. Keep its proof dependencies independent of any assumption about priority. The closest comparisons located were [Caldwell and Komatsu](https://math.colgate.edu/~integers/k36/k36.pdf) and [Granville and Pappalardi](https://arxiv.org/abs/2601.10296). Here a bounded inner exponent can be chosen afresh for each outer exponent. This comparison does not establish priority.

## Open questions

Determine the sharp test for four primes. Decide whether a transversal for all minimum weak covers must meet every genuine proper cover of the same size. The density result alone cannot rule out exceptional bases. Reduce the remaining native checks in the five-prime proof and seek certificates for the six-prime computation.
