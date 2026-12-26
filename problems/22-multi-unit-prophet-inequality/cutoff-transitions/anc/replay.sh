#!/bin/sh
# Run from any directory. Every run uses a fresh output directory.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
dest=$(mktemp -d "${TMPDIR:-/tmp}/cutoffs.XXXXXXXX")
echo "Fresh outputs in $dest"
cd "$src"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra \
    -fsanitize=signed-integer-overflow,shift -fno-sanitize-recover=all \
    upper_pair.cpp -o "$dest/upper_pair"
python3 -I -B scalars.py >"$dest/scalars.txt"
python3 -I -B -u prices.py >"$dest/prices.txt"
"$dest/upper_pair" <"$dest/prices.txt" >"$dest/pair.txt"
python3 -I -B -u ordinary.py >"$dest/ordinary.txt"
python3 -I -B -u alternate.py "$dest/ordinary.txt" >"$dest/alternate.txt"
python3 -I -B -u two.py "$dest/prices.txt" >"$dest/two.txt"
python3 -I -B -u upper.py >"$dest/upper.txt"
python3 -I -B -u lower.py >"$dest/lower.txt"
python3 -I -B combine.py "$dest" >"$dest/combine.txt"
cat "$dest/combine.txt"
echo "All comparisons passed"
