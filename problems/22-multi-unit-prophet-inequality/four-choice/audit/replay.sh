#!/bin/sh
# Run in audit/. Requires the primary sources and inputs one level up.
set -eu
out=$(mktemp -d "$PWD/checks.XXXXXXXX")
echo "$out"
python3 -I -B constants.py
python3 -I -B errors.py
for test in grid dump coverage
do
    "${CXX:-c++}" -std=c++17 -O3 "$test.cpp" -o "$out/$test"
done
"$out/coverage"
"$out/dump" > "$out/grid.txt"
"$out/grid" < "$out/grid.txt"
"${CXX:-c++}" -std=c++17 -O3 ../search.cpp -o "$out/search"
for n in 5 6 7 11 23 32 77 401 499 500 888 1799 1800
do
    "$out/search" ../seed.txt "$n" "$n" .08 "$out/w$n" >> "$out/sample"
done
python3 -I -B adjoint.py
python3 -I -B direct.py
python3 -I -B ordinary.py "$out/search"
cd "$out"
python3 -I -B ../finite.py
python3 -I -B ../joins.py
