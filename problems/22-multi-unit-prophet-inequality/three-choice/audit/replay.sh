#!/bin/sh
# Run from the directory containing upper.cpp. Results stay in work.
set -eu
work=$(mktemp -d "$PWD/audit-run.XXXXXXXX")
echo "$work"
cd "$work"
clang++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all ../search.cpp -o proposal
clang++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all ../fast.cpp -o fast-proposal
for n in 4 5 6 7 8 9 11 17 32 55
do
  ./proposal ../seed.txt "$n" "$n" .08 "$n.witness" >"$n.row" 2>"$n.trace"
done
for n in 5200 9000
do
  ./fast-proposal ../seed.txt "$n" "$n" .08 "$n.witness" >"$n.row" 2>"$n.trace"
done
python3 -I -B ../audit/finite.py >finite.log
python3 -I -B ../audit/wide.py >wide.log
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all ../audit/grid-check.cpp -o grid-check
./grid-check >grid.log
python3 -I -B ../audit/interpolation.py >interpolation.log
python3 -I -B ../audit/coverage.py >coverage.log
cat coverage.log grid.log interpolation.log finite.log wide.log
