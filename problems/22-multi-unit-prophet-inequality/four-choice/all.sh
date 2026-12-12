#!/bin/sh
# Run from the archive's anc directory or the four-choice directory.
set -eu
out=$(mktemp -d "$PWD/run.XXXXXXXX")
echo "$out"
for program in search upper
do
    "${CXX:-c++}" -std=c++17 -O3 "$program.cpp" -o "$out/$program"
done
python3 -I -B odds.py
"$out/upper" h.txt 1800 40 60
python3 -I -B lower.py
"$out/search" seed.txt 5 1800 .08 > "$out/first"
python3 -I -B combine.py --write "$out/bounds.txt" "$out/first"
