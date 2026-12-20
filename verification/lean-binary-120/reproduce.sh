#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
pilot=verification/lean-binary-120
build=.lake/build/lib/lean
generated=$(mktemp)
trap 'rm -f -- "$generated"' EXIT

python3 "$pilot/generate.py" > "$generated"
cmp "$generated" "$pilot/Band118Pilot.lean"
lake build +CriticalPrimes +ProgressionFast
lake env lean --root="$pilot" -o "$build/Band118Pilot.olean" "$pilot/Band118Pilot.lean"
lake env leanchecker -v Band118Pilot
