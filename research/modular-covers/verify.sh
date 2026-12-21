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
(cd "$src" && python3 review_checks.py)
python3 "$src/check_independent.py"
python3 "$src/check_optimal_sets.py"
python3 "$src/check_avoiding_57.py"
python3 "$src/check_unbounded.py"
python3 "$src/check_joint_6_18.py"
python3 "$src/check_five_progression.py"
mkdir "$build/standalone"
cp "$src"/{classify_three_prime.py,check_five_branch.py,check_optimal_sets.py} "$build/standalone/"
python3 "$build/standalone/classify_three_prime.py"
cmp "$src/finite-7-without-5.csv" "$build/standalone/finite-7-without-5.csv"
python3 "$src/check_three_prime_residues.py"
python3 "$src/check_residual_seven.py"
lake env bash -ec '
    src=$1
    build=$2
    export LEAN_PATH="$build:$LEAN_PATH"
    modules=(PowerRelations ModularCovers CoverBezout CoverTables CoverClassification CoverFamilies Audit CoverWithout57 CoverAvoiding57Lower CoverSharedEarly CoverStructural CoverShared45 CoverThreeAnchors CoverAnchorMinimal CoverUnbounded CoverJoint6_18 CoverJointWitness CoverJointResultant CoverFiveProgression CoverFiveAuxiliary CoverFiveBranch
        CoverFiveGenuine CoverSevenPeriod CoverSevenFinite CoverSevenJoint CoverSevenNecessary
        CoverSevenAnchor3_9 CoverSevenAnchor3_15 CoverSevenAnchor4_9 CoverSevenAnchor4_15
        CoverSevenSplit CoverSevenAnchor3_33 CoverSevenAnchor4_33 CoverSevenVariable CoverSevenBounds CoverSevenAnchorRoots CoverSevenReject CoverSevenMixed
        CoverSevenResidualTools CoverSevenResidualRows CoverSevenResidual3_1 CoverSevenResidual3_2
        CoverSevenResidual4_1 CoverSevenResidual4_2 CoverSevenResidual4_3 CoverSevenResidualCheck CoverSevenComplete
        CoverSevenAnchor3_7 CoverSevenAnchor5_9 CoverWithout57Roots CoverWithout57Rows CoverWithout57Complete CoverGenuineClassification CoverWitnessForcing CoverOptimalUniversal CoverOptimalFamilies)
    for module in "${modules[@]}"; do
        lean --root="$src" -o "$build/$module.olean" "$src/$module.lean"
    done
    for module in "${modules[@]}"; do
        leanchecker -v "$module"
    done
' _ "$src" "$build"
