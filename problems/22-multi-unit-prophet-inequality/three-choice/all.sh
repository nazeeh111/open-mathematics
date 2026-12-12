#!/bin/sh
# Run from the archive's anc directory or from three-choice.
set -eu
out=$(mktemp -d "$PWD/run.XXXXXXXX")
echo "$out"
for program in search fast upper
do
    "${CXX:-c++}" -std=c++17 -O3 "$program.cpp" -o "$out/$program"
done
python3 -I -B lower.py
python3 -I -B falsify.py
"$out/upper" h.txt 9000 50 30
"$out/search" seed.txt 4 5200 .08 > "$out/first"
"$out/fast" seed.txt 5200 9000 .08 > "$out/second"
python3 -I -B combine.py --write "$out/bounds.txt" "$out/first" "$out/second"
