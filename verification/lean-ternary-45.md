# Base 3 Lean certificates above 3^43

The starting revision is `6ba60705dfdcfd8d26104f2dbaf8424711fb016c`.
The new certificates use the existing `PowerCover.certify` theorem. It
checks the CRT splits, modular filter masks, bounds on exponents and shifts,
and a proper-divisor witness for each surviving bit. The public theorems
use the existing list of small terms and `PowerRelations.base3_iff`.

| Generated file | Lean certificate | First included | Exclusive stop | Exponent cap |
| --- | --- | ---: | ---: | ---: |
| `TernaryTo44.lean` | `Gap43.empty` | $3^{43}+1$ | $3^{43}+468$ | 42 |
| `TernaryTo44.lean` | `Band43.empty` | $3^{43}+468$ | $3^{44}+468$ | 43 |
| `TernaryTo45.lean` | `Band44.empty` | $3^{44}+468$ | $3^{45}+1$ | 44 |

The 467-integer gap immediately above $3^{43}$ uses exponent cap 42,
which keeps the proper-divisor inequality valid across the gap. The
same strict inequality governs the join at $3^{44}+468$. The final
certificate includes $3^{45}$.

## Reproduction

From the repository root with pinned Lean 4.30.0 and Mathlib v4.30.0:

```sh
python3 generate_ternary.py --check --module 44
python3 generate_ternary.py --check --module 45
python3 -m unittest -v test_ternary
LEAN_NUM_THREADS=1 lake build Ternary45
for module in TernaryTo44 Ternary44 TernaryTo45 Ternary45; do
    LEAN_NUM_THREADS=1 lake env leanchecker -v "$module" || exit
done
```

Omit `--check` to regenerate the selected file. Each replay command starts
a separate process. The new theorem axiom audits run during the Lake build.

## Verification results

The inclusive endpoint is $3^{45}=2{,}954{,}312{,}706{,}550{,}833{,}698{,}643$.
The classifications are `PowerCover.A067527To45` and
`PowerCover.relaxed3To45`. Their $3^{44}$ counterparts are recorded as
separate theorems. Both generated files matched regeneration byte for
byte, and all five `test_ternary` tests passed. The four modules passed
isolated kernel replay. All four public classifications depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

[Replay and axiom logs](lean-ternary-45/)
