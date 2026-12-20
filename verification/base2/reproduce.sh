#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if (( $# != 0 && $# != 2 )); then
    echo "Usage: bash reproduce.sh [FIRST_BIT LAST_BIT]" >&2
    exit 2
fi
first=${1:-116}
last=${2:-134}
if [[ ! $first =~ ^(11[6-9]|12[0-9]|13[0-4])$ || ! $last =~ ^(11[6-9]|12[0-9]|13[0-4])$ ]] ||
   (( first > last )); then
    echo "Require 116 <= FIRST_BIT <= LAST_BIT <= 134." >&2
    exit 2
fi

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

flags=()
if [[ ${BASE2_NATIVE:-0} == 1 ]]; then flags+=(-march=native); fi
"${CXX:-g++}" -std=c++20 -O3 "${flags[@]}" -Wall -Wextra -Werror search.cpp -lgmpxx -lgmp -o "$build/search"
"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror check.cpp -o "$build/check"
python3 test_search.py -v
for ((bit=first; bit<=last; ++bit)); do
    wheel=6
    if (( bit >= 121 )); then wheel=7; fi
    "$build/search" "$bit" "$wheel" 0 0 0 2000
done
for ((bit=first; bit<=last; ++bit)); do
    python3 plan.py "$bit" --cap 2000 | "$build/check"
done
