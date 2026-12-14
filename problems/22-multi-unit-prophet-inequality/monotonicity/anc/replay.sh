#!/bin/sh
# Run with sh from the ancillary directory. Output files go in a fresh subdirectory.
set -eu
out=$(mktemp -d "$PWD/run.XXXXXXXX")
echo "Output directory $out"
for name in tilt rectangles bands; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -ffp-contract=off "$name.cpp" -o "$out/$name"
done
echo 'Checking the lower estimate'
"$out/tilt"
echo 'Checking the bounded rejection budgets'
"$out/rectangles" < rectangles.txt > "$out/rows.txt"
python3 -I -B cover.py "$out/rows.txt"
echo 'Checking the continuous regions'
"$out/bands" < bands.txt > "$out/regions.txt"
python3 -I -B check_bands.py "$out/regions.txt"
echo 'All comparisons passed'
