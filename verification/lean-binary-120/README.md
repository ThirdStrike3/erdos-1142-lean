# Lean pilot above 2^118

The pilot starts from `6ba60705dfdcfd8d26104f2dbaf8424711fb016c`.
`Sieve.Band118Pilot.exclusion` excludes every `Sieve.Clear` candidate in
the inclusive interval

```text
[332306998946228968225951765070086145, 332307537211366059363921663935768310]
```

The left endpoint is 2^118 + 1. The right endpoint is the last multiple
of 501298473603407557935 in the checked half-open multiplier interval
[662892501063403, 662893574805227), which has 2^30 positions. Lean checks
the forced divisor, the endpoint conversion, the split and filter
tables, and all empty masks. Both conventions imply `Sieve.Clear` by
`Erdos1142.clear_of_mem` and `Erdos1142.weaken` in `Proof.lean`.
The anchored pilot therefore extends the preceding numerical interval
covered by the Lean exclusions up to this exact endpoint.

The axiom audit of `covered` and `exclusion` reports `propext`,
`Classical.choice` and `Quot.sound`. All closed pilot checks use
`decide +kernel`. The pinned Lean and Mathlib versions are 4.30.0.

## Reproduce

From the repository root, with the pinned toolchain on PATH, run

```sh
bash verification/lean-binary-120/reproduce.sh
```

This compares the generated source with the saved pilot, builds the
two prerequisite modules and their dependencies, elaborates the pilot,
and replays the pilot module with Leanchecker. The target list limits
the build to dependencies of the pilot. On this instance the Mathlib
cache download returned HTTP 403. A copy of the existing package cache
served most dependencies, and Lake built the missing `Mathlib.Data.Nat.ModEq`
target locally. Project oleans from the older checkout lacked declarations
required by the pinned sources, so Lake rebuilt those targets.

## Full-band feasibility

The generator can emit repeatable samples of complete CRT leaf checks
with full-band endpoints. Each sample starts at the representative of
a CRT leaf selected with a fixed seed. It includes the same periodic
masks and early exit as the progression checker. A sample establishes
the stated empty-mask equalities for its leaves.

For example, generate 64 checks for band 118 with the medium wheel and
replay the resulting module as follows.

```sh
pilot=verification/lean-binary-120
work=$(mktemp -d)
python3 "$pilot/generate.py" --benchmark 118 --wheel medium --samples 64 > "$work/Sample.lean"
lake env lean --root="$work" -o .lake/build/lib/lean/Sample.olean "$work/Sample.lean"
lake env leanchecker -v Sample
```

The three wheel choices describe the width of the bitmaps. For a
candidate full-band source size, run `python3 verification/lean-binary-120/generate.py --estimate-source 118 --wheel wide`.
The generator uses the existing prefix layout and counts source bytes
in memory. Across the three wheel choices it generates 15 modules and
1.73 MB for band 118, plus 14 modules and 1.50 MB for band 119.

The warm pilot reproduction exited 0 in 20.626 seconds with peak reported
RSS of 1,312,732 KiB. The saved [run log](results.txt) includes the kernel
replay and axiom audit.

| Band | Wheel | CRT leaves | Checks replayed | Sample replay (seconds) | Estimated full replay |
|---:|---|---:|---:|---:|---:|
| 118 | medium | 380,835 | 64 | 12.239 | 12.7 hours |
| 119 | medium | 316,800 | 64 | 14.127 | 13.3 hours |
| 118 | narrow | 20,945,925 | 64 | 10.256 | 521 hours |
| 119 | narrow | 17,107,200 | 64 | 9.900 | 406 hours |

The estimate subtracts the replay time of a control module that imports the
same dependencies and defines the tile table without the sample equalities.
The controls took 4.527 and 4.433 seconds. The resulting time per leaf is
multiplied by the full leaf count. These are rough serial projections for
the measured checker, without a model of production sharding or host
contention. Even two wide-wheel checks exhausted the Cloud memory limit
during elaboration, so that layout produced no usable replay rate. The
full certificate through 2^120 remains open in this branch. The exact
verified endpoint is the pilot endpoint above.
