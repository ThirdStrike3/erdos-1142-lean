# Contiguous Lean exclusion above 2^118

`Sieve.Band118Extension.exclusion` excludes `Sieve.Clear` on the inclusive
interval

```text
[332306998946228968225951765070086145, 332444794821407472026782758049553444]
```

The first endpoint is $2^{118}+1$. Both the strict and relaxed definitions
imply `Sieve.Clear` by the existing `Erdos1142.clear_of_mem` and
`Erdos1142.weaken` in `Proof.lean`. The preceding interval through $2^{118}$
is covered by the existing classification theorems.

Lean checks the forced divisor $501298473603407557935$, rounding into
multiplier coordinates, modular filters, CRT splits, all 16 empty blocks,
and the matching endpoints of every join. The covered half-open multiplier
interval is $[662892501063403,663167378970347)$, with $2^{38}$ positions.
The existing short-mask kernel checker is reused. `check.py` compares the
generated source byte for byte and independently sieves every CRT lane.

Run `bash verification/lean-binary-119/reproduce.sh` with pinned Lean 4.30.0
and Mathlib. The build took 49.65 seconds and isolated kernel replay took
49.37 seconds. The certificate depends on `propext`, `Classical.choice`
and `Quot.sound`. The interval ends inside the first band toward $2^{119}$.
