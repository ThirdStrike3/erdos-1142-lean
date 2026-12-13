#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "${1:?Usage: bash verify.sh /path/to/erdos-1142-lean}" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_NUM_THREADS=1
if [[ -x "$checkout/.tools/lean-4.30.0-linux/bin/lake" ]]; then
    export PATH="$checkout/.tools/lean-4.30.0-linux/bin:$PATH"
fi
cd "$checkout"
cmp "$src/lean-toolchain" lean-toolchain
python3 -c 'import json
packages = json.load(open("lake-manifest.json"))["packages"]
assert next(p["rev"] for p in packages if p["name"] == "mathlib") == "c5ea00351c28e24afc9f0f84379aa41082b1188f"'
python3 "$src/check_covers.py"
python3 "$src/check_independent.py"
python3 "$src/check_optimal_sets.py"
python3 "$src/check_avoiding_57.py"
python3 "$src/check_unbounded.py"
lake env bash -ec '
    src=$1
    build=$2
    export LEAN_PATH="$build:$LEAN_PATH"
    modules=(PowerRelations ModularCovers CoverBezout CoverTables CoverClassification CoverFamilies Audit CoverWithout57 CoverAvoiding57Lower CoverSharedEarly CoverStructural CoverShared45 CoverThreeAnchors CoverAnchorMinimal CoverUnbounded)
    for module in "${modules[@]}"; do
        lean --root="$src" -o "$build/$module.olean" "$src/$module.lean"
    done
    for module in "${modules[@]}"; do
        leanchecker -v "$module"
    done
' _ "$src" "$build"
