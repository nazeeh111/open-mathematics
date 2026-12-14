#!/bin/sh
# Recompute all alternative bounds with the same parameter regions.
set -eu
cd "$(dirname "$0")"
audit=$PWD
out=$(mktemp -d "$audit/run.XXXXXXXX")
cd ../anc
echo "Output directory $out"
for name in large rect tri; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -I. -ffp-contract=off \
        -fsanitize=signed-integer-overflow,shift -fno-sanitize-recover=all \
        "$audit/$name.cpp" -o "$out/$name"
done
for name in derivatives series small cell; do
    python3 -I -B "$audit/$name.py"
done
python3 -I -B "$audit/laws.py" ../../ordered-cuts/finite-search
sh "$audit/prior.sh" ../..
"$out/large"
python3 -I -B "$audit/domains.py" bands.txt > "$out/domains.txt"
"$out/tri" < "$out/domains.txt" > "$out/regions.txt"
python3 -I -B check_bands.py "$out/regions.txt"
"$out/rect" < rectangles.txt > "$out/rows.txt"
python3 -I -B cover.py "$out/rows.txt"
python3 -I -B "$audit/coverage.py" . "$out/rows.txt" "$out/regions.txt"
echo 'All alternate comparisons passed'
