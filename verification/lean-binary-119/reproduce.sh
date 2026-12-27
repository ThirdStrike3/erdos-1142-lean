#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
root=verification/lean-binary-119
build=.lake/build/lib/lean
export LEAN_NUM_THREADS=1

python3 "$root/check.py"
lake build +CriticalPrimes +ProgressionFast +PowerCover
time lake env lean --root="$root" -o "$build/Band118Extension.olean" "$root/Band118Extension.lean"
time lake env leanchecker -v Band118Extension
time lake env lean --root="$root" -o "$build/Band118Terms.olean" "$root/Band118Terms.lean"
time lake env leanchecker -v Band118Terms
