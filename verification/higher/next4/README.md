# Base four through 4^22

Two exact numerical searches found no additions to A100348 or A067528 in
(274877906944, 17592186044416]. The full scan from 5 has 101 strict and
103 relaxed terms. The last is still 212973348315 in both lists.

Run `bash replay.sh` here to rebuild and compare both runs byte for byte.
Run `python3 compare.py` for just the archived comparisons. GCC with
128-bit integer support and Python 3.10+ suffice.

* The first search changes only the exponent in ../scan.cpp. It checks
  251 values directly after each power, then sieves 64 positions at a time
  using primes through 251. It tested 10553842 candidates in total.
* check.cpp starts one band earlier than the extension, recovering the
  previous addition as a positive control. In each band (x,4x] it tests
  the first 463 integers directly. Thereafter every eligible difference
  exceeds 463, so any factor at most 463 certifies compositeness. Even
  at 4x the largest eligible power is x. A difference of 1 is accepted.
* For each wheel prime, the checker adds a CRT basis vector times every
  allowed residue. This enumerates all possible starts modulo the product
  D exactly once. In a block beginning at a, word t of a prime's stream
  starts at residue 64Dt. Choosing t = a/(64D) modulo that prime aligns
  the mask. The extra 64 words permit contiguous reads across the period.
  Final partial blocks are clipped before testing. All offsets fit in
  64 bits, including a times the inverse (less than 2^44 times 463).
* Fermat checks in bases 2 and 3 respectively only reject candidates.
  Trial division confirms surviving differences. The two searches share
  no sieve or primality code. check.txt gives inclusive endpoints,
  candidate counts and relaxed hits, including strict hits.

These are finite computations. The formal classification at the parent
commit reaches 4^19.

## Partial Lean extension

NextFour.excluded proves that neither convention admits an integer in
(4^19, 4^19 + 2^32], ending at 279172874240. It applies Listed.certify
with powers through 18 for the first 467 positions and through 19 from
offset 468. Thus every sieve divisor is strictly smaller than the
difference. The relaxed exclusion follows from A067528_iff.
The rest of the search through 4^22 is numerical only.

With the pinned Lean 4.30.0 and Mathlib, from the repository root run

```bash
set -euo pipefail
d=verification/higher/next4
python3 -B "$d/generate.py" | cmp - "$d/NextFour.lean"
lake build ListedCover
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$(python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')"
tmp=$(mktemp -d)
cp "$d/NextFour.lean" "$tmp/"
cd "$tmp"
export LEAN_PATH=".:$LEAN_PATH"
lean -o NextFour.olean NextFour.lean
leanchecker -v NextFour
```

Use the repository toolchain on PATH in the temporary directory.
The generated empty lookup has one unused-argument warning.
