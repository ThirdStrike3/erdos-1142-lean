#!/usr/bin/env bash
# Rebuild the lower bound independently of the root project's target list.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
python3 "$src/generate_four.py" | cmp - "$src/FourRows.lean"
cd "$src/../.."
lake env bash -eu -o pipefail -c '
  src=$1
  build=$2
  export LEAN_PATH="$build:$LEAN_PATH"
  lean --version
  for m in PowerRelations ModularCovers FourCertificate FourRows FourLower; do
    dir="$src"
    case "$m" in PowerRelations|ModularCovers) dir="$src/../modular-covers";; esac
    lean --root="$dir" -o "$build/$m.olean" "$dir/$m.lean" | tee "$build/$m.log"
  done
  for name in all_rows candidates six_le; do
    grep -Fqx "'\''ModularCovers.Four.$name'\'' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build"/Four*.log
  done
  leanchecker -v PowerRelations ModularCovers FourCertificate FourRows FourLower
' _ "$src" "$build"
