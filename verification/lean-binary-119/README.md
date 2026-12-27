# Contiguous Lean exclusion above 2^118

`Sieve.Band118Extension.exclusion` excludes `Sieve.Clear` on the inclusive
interval

```text
[332306998946228968225951765070086145, 332858182446942452135996847705955364]
```

The first endpoint is $2^{118}+1$. The preceding interval through $2^{118}$
is covered by the existing classification theorems.
`Band118Terms` checks the exclusion directly for the strict and relaxed
base-2 definitions as well.

Lean checks the forced divisor `501298473603407557935`, rounding into multiplier coordinates,
modular filters, CRT splits, all 64 empty blocks, and the matching endpoints of
every join. The checked half-open multiplier interval is `[662892501063403,663992012691179)`,
with $2^{40}$ positions. The endpoint includes the integers before the
first unchecked multiple. The existing short-mask kernel checker is reused.
`check.py` compares the generated source byte for byte and independently
sieves every CRT lane.

Run `bash verification/lean-binary-119/reproduce.sh` with pinned Lean 4.30.0
and Mathlib. The 64-block certificate build took 2m35.453s and isolated
kernel replay completed in this checkout. Its wall time includes the
pause. The replay log records the CPU times separately. The public theorems depend
only on `propext`, `Classical.choice` and `Quot.sound`.
The interval ends inside the band toward $2^{119}$.
