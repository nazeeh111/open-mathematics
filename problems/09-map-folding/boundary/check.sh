#!/bin/sh
# Pass a fresh destination and maximum width in 5..11.
set -eu
cd "$(dirname "$0")"
out=${1:-../.verification/boundary}
limit=${2:-8}
case "$limit" in 5|6|7|8|9|10|11) ;; *) exit 2 ;; esac
mkdir -p "$out"
out=$(cd "$out" && pwd)
export PYTHONDONTWRITEBYTECODE=1
"${CXX:-c++}" -std=c++17 -O3 physical.cpp -o "$out/physical"
"${CXX:-c++}" -std=c++17 -O3 fast.cpp -o "$out/fast"
n=2
while test "$n" -le "$limit"; do
  "$out/physical" "$n" >"$out/good$n"
  "$out/fast" "$n" "$out/good$n"
  n=$((n+1))
done
python3 compare.py "$out" "$limit"
