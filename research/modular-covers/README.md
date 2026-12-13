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
rows and does not certify completeness on its own. The new classification
has yet to be formalized in Lean. The Lean files and companion replay
log are identical to Version 1.
