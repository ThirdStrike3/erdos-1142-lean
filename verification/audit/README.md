# Early binary certificate audit

Initial checkout was a fresh shallow clone of main, clean at
`3df594164962020fc9bbb51055851f27c730fdca`. No previous workspace
checkout was mounted. Lean 4.30.0 release d024af099ca4bf2c86f649261ebf59565dc8c622,
Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f. The early chain
through Certificate77 imports only Std and project modules.

## Reproduce from the repository root

Put the pinned Lean bin directory first on PATH. Use fresh output folders.

```sh
export LEAN_NUM_THREADS=1
p=$PWD/verification/audit/profile.py
w=$(mktemp -d)
mkdir "$w/old"
git archive 3df5941 Sieve.lean Certificate.lean Segment.lean generate.py search.py | tar -x -C "$w/old"
(cd "$w/old" && python3 "$p" . Sieve Certificate Segment)
python3 "$p" "$w/new" Sieve Certificate Segment Certificate52 Certificate53 Certificate59 Certificate61 Certificate66 Extension64 Certificate77
LEAN_PATH="$w/new" lean verification/audit/AuditBands.lean
python3 -m unittest -v test_search
python3 verify.py --replay
bash research/modular-covers/verify.sh "$PWD"
(cd research/modular-covers && sha256sum -c SHA256SUMS)
```

Columns are module, process, exit, wall seconds, user CPU seconds,
peak RSS KiB, source bytes and olean bytes. Each row starts a new
process. Lean includes elaboration, kernel checking and writing the
object. Leanchecker replays the individual module with dependencies
already compiled. The measurements include process startup. Other
builds ran concurrently on two CPUs. Compare CPU times as well as wall
times. Do not attribute variation in unchanged downstream modules to
this patch.

`base.txt` and `late.txt` profile the original modules. `final.txt`
uses the edited sources. The numbered old/new runs repeat the
comparison on the affected modules. For the two discarded intermediate
variants run `experiment.py` from the extracted old directory, passing
a fresh output directory and optionally `--bounds`, then run
`python3 generate.py` and the profiler there. The bounds pilot included
an appended `#print axioms Sieve.exclude`. These variants replaced
`keep` and are for timing only. The retained implementation preserves
its original signature and adds a private lemma.

## Scope

The original mask test reconstructs the six-bit exponent witnesses
independently. The new test also checks inverse multiplication and the
exact complement of each generated mask. Lean only needs coverage,
so extra retained bits are sound. `AuditBands.lean` tests a missing bit,
a bad inverse, and strict threshold equality. For each band the upper
index bound is shared. Lower thresholds still require strict inequality
at the candidate even when the band endpoint equals the threshold.
The seven band statements and `exclude` are unchanged.

The later CRT certificates already use short-circuit masks and
prune terminal prefixes. Historical figures in RESEARCH_LOG.md for
bands 111–113 predate later optimizations and are not current timings.

## Results

Three runs per variant for Certificate, reporting medians. Original
uses base, old1 and old2. Retained uses packed, packed1 and packed2.
The first run for each came from profiling or piloting. All three
retained inputs match the generated file byte for byte.

| Process | Original user s | Retained user s | Original wall s | Retained wall s | Original RSS KiB | Retained RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| lean | 9.893 | 3.451 | 17.250 | 5.800 | 827164 | 825276 |
| leanchecker | 5.062 | 1.228 | 11.647 | 2.607 | 686264 | 688408 |

Certificate source went from 20,221 to 14,706 bytes and olean
from 1,037,728 to 620,632. Including Segment, where maskPass used
to live, totals went from 24,834 to 17,980 and from 1,446,456 to
949,608 bytes respectively. No material memory improvement.

Inverse witnesses alone (test.txt) used 9.743 user seconds to
compile and increased Certificate.olean to 1,124,368 bytes. Reusing
the upper bound (fast.txt) changed that tradeoff. The intermediate
version preserving the public keep lemma (final, new1, new2) wrote
645,392 bytes. Packaging both constant comparisons in keepMask
saved another 24,760 object bytes. The timings do not isolate a
speedup for this last packaging change alone. See chain.txt for
the retained implementation through the segmented bands.

Reproduce the two pilots using the old tree from above.

```sh
a=$PWD/verification/audit
(cd "$w/old" && python3 "$a/experiment.py" "$w/masks" && python3 "$a/experiment.py" "$w/bounds" --bounds)
(cd "$w/masks" && python3 generate.py && python3 "$p" . Sieve Certificate Segment)
(cd "$w/bounds" && python3 generate.py && echo '#print axioms Sieve.exclude' >>Certificate.lean && python3 "$p" . Sieve Certificate Segment)
```

## Project-wide measurements

`replay.log` is the combined output of `python3 verify.py --replay`
on the retained sources. Generate the table from the same build directory
with `python3 verification/audit/summarize.py verification/audit/replay.log > verification/audit/modules.csv`.
The script requires one successful replay per Lake root. Lake reports
rounded build wall times. The verifier measures each fresh leanchecker
process including Lake startup. RSS is peak resident memory during
replay, in MiB. The early-chain process measurements above also include
compiler RSS. Do not compare those KiB values directly with this table.

The pinned companion dependency build ran concurrently during part
of the main build. Use these wall times to locate expensive modules.
Use the repeated early-module comparison above for the change in CPU
cost. The remaining segmented and CRT bands retain their original inputs.
