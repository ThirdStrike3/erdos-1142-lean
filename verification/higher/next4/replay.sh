#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed 's/? 19 : 21/? 22 : 21/' ../scan.cpp > "$tmp/scan.cpp"
for name in scan check; do
    src=check.cpp
    if [[ $name == scan ]]; then src="$tmp/scan.cpp"; fi
    g++ -std=c++17 -O3 -Wall -Wextra -Werror "$src" -o "$tmp/$name"
done
"$tmp/scan" 4 > "$tmp/scan.json"
"$tmp/check" > "$tmp/check.txt"
cmp scan.json "$tmp/scan.json"
cmp check.txt "$tmp/check.txt"
python3 -B compare.py
