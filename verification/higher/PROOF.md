# Membership of 212973348315 in base 4

[Base4Witness.lean](../../Base4Witness.lean) proves
`Base4Witness.strict : PowerRelations.Strict 4 212973348315` and
`Base4Witness.relaxed : PowerRelations.Relaxed 4 212973348315`.
The proof bounds the exponent by 18 using monotonicity and handles
all positive exponents below 19 individually. It proves membership only.

The module imports PowerRelations and Mathlib.NumberTheory.LucasPrimality.
For each Lucas step, Lean checks a complete prime factorization of p − 1,
then verifies the full power and each reduced power modulo p.
The modular exponentiation lemma halves the exponent 38 times, enough
to reach zero for these inputs. The 103 shared primality proofs comprise
63 Lucas steps and 40 small primes checked by kernel reduction.
The Python generator supplies data only. The separate trial division
script checks every difference directly through its integer square root.

## Replay from the repository root

Use Lean 4.30.0 and the manifest's mathlib revision
`c5ea00351c28e24afc9f0f84379aa41082b1188f`. With dependencies available,
run the following commands. The standalone module needs no Lake root entry.

```bash
set -euo pipefail
lake build PowerRelations Mathlib.NumberTheory.LucasPrimality
lake env lean -o .lake/build/lib/lean/Base4Witness.olean Base4Witness.lean
lake env leanchecker -v PowerRelations Base4Witness
python3 verification/higher/certificates.py |
  cmp - <(sed -n '/^-- BEGIN generated/,/^-- END generated/{ /^--/!p; }' Base4Witness.lean)
python3 verification/higher/witness.py | cmp - verification/higher/differences.txt
```

Both axiom queries and the replay succeeded with this output.

```text
'Base4Witness.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Base4Witness.relaxed' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying Base4Witness
replaying PowerRelations
```

With dependencies already built, wall times on the cloud machine were
14.91 seconds for Lean compilation including the audit, 14.53 seconds for
replay of both modules and 0.78 seconds for independent trial division.
