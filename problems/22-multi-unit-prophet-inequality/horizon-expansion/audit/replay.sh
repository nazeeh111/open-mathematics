#!/bin/sh
# Run from the audit directory with Python 3.8+ and GCC or Clang.
set -eu
root=$PWD
out=$(mktemp -d "$root/test.XXXXXXXX")
echo "$out"
cp ../actions.txt ../uniform100.txt "$out/"
cp ../bounds.txt "$out/recheck.txt"
cd "$out"
python3 -I -B "$root/entropy.py"
python3 -I -B "$root/words.py"
python3 -I -B "$root/tightest.py"
python3 -I -B "$root/independent.py"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -ftrapv "$root/independent.cpp" -o independent
./independent > independent.txt
python3 -I -B "$root/compare.py"
echo "Independent checks complete."
