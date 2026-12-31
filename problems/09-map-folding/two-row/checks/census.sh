#!/bin/sh
set -eu
root=$(CDPATH= cd "$(dirname "$0")" && pwd)
out=${1:?choose a fresh working directory}
limit=${2:-8}
mkdir "$out"
cxx=${CXX:-c++}
"$cxx" -O3 -std=c++17 -Wall -Wextra -Werror "$root/census.cpp" -o "$out/census"
"$cxx" -O3 -std=c++17 "$root/../../boundary/physical.cpp" -o "$out/physical"
i=1
while [ "$i" -le "$limit" ]; do
  "$out/physical" "$i" > "$out/orders$i"
  "$out/census" "$i" "$out/orders$i"
  i=$((i+1))
done
