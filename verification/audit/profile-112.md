# CertificateFrom112

Base commit 6ba60705dfdcfd8d26104f2dbaf8424711fb016c. Lean 4.30.0
(d024af099ca4bf2c86f649261ebf59565dc8c622), mathlib
c5ea00351c28e24afc9f0f84379aa41082b1188f.

Moving 149 into the fourth CRT split and 41 into the terminal filters
preserves the 50 moduli, 513 shards and shared validation proofs.
Each shard now checks 37 branches of at most 1,908,802 bits each
(previously 21 of at most 6,936,865). The surviving fraction at this
split drops from 21/41 to 37/149.

| Split | Process | Wall s | User s | Peak RSS KiB | Source bytes | Olean bytes |
|---|---|---:|---:|---:|---:|---:|
| 41 | lean | 641.344 | 587.056 | 2594212 | 107993 | 1757328 |
| 149 | lean | 390.151 | 363.549 | 1957508 | 108248 | 1792184 |
| 41 | leanchecker | 418.352 | 387.429 | 2227624 | 107993 | 1757328 |
| 149 | leanchecker | 298.912 | 282.740 | 1528996 | 108248 | 1792184 |

One run each, isolated output directories, concurrent on a shared Linux
host with other probes. Wall times can vary. Both processes exited zero
for each version. Both public theorems use only propext, Classical.choice
and Quot.sound. The independent bounded sieve found no survivor in band
112. Without 409, index 16633641034281 survives (exponent 97 eliminates
it modulo 409). In a separate table check Lean rejected changing the
split inverse for 149 from 137 to 138.

## Reproduce from the branch root

Use the pinned Lean binaries on PATH. Preserve Lake's dependency paths
in a temporary copy of the existing single-thread profiler.

```bash
set -e
lake build CriticalPrimes ProgressionFast
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
w=$(mktemp -d)
mkdir "$w/base" "$w/new"
git show 6ba60705:CertificateFrom112.lean > "$w/base/CertificateFrom112.lean"
cp CertificateFrom112.lean "$w/new/"
sed 's/LEAN_PATH=str(out)/LEAN_PATH=str(out)+":"+os.environ["LEAN_PATH"]/' \
  verification/audit/profile.py > "$w/profile.py"
(cd "$w/base" && python3 "$w/profile.py" . CertificateFrom112) &
pid=$!
(cd "$w/new" && python3 "$w/profile.py" . CertificateFrom112)
wait "$pid"
cat "$w"/*/*.log
python3 -m unittest test_progression.ProgressionTests.test_boundaries_and_regeneration \
  test_progression.ProgressionTests.test_band112_removed_filter
python3 - <<'PY'
import test_progression as t
t.BANDS = (112,)
t.ProgressionTests('test_independent_progressions').debug()
PY
```
