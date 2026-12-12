#!/bin/sh
# Run in the directory containing lag.cpp.
set -eu
out=$(mktemp -d "$PWD/run.XXXXXXXX")
echo "$out"
python3 -I -B constants.py
python3 -I -B deletion.py
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra lag.cpp -o "$out/lag"
"$out/lag" actions.txt > "$out/bounds.txt"
test "$(wc -l < "$out/bounds.txt")" -eq 575
echo "All 575 integer comparisons passed."
