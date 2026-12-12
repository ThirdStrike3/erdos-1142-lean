#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror search.cpp -o "$build/search"
"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror check.cpp -o "$build/check"
python3 test_search.py -v
for bit in 116 117 118 119 120; do
    "$build/search" "$bit" 6 0 0 0 2000
done
for bit in 116 117 118 119 120; do
    python3 plan.py "$bit" --cap 2000 | "$build/check"
done
