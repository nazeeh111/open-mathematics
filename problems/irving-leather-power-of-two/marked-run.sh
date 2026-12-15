#!/bin/sh
# Run from this directory. An interrupted run cannot supply a certificate.
set -eu
ranks="2 3 4"
mode=""
if [ "${2-}" = classify ]; then
  ranks="3 4"
  mode="-DCLASSIFY"
fi
for rank in $ranks; do
  limit=24
  if [ "$rank" = 2 ]; then limit=18; fi
  flags=-DCUT_CHAIN_COVERS
  if [ "${1-}" = audit ]; then flags=-DMARKED_AUDIT; fi
  exe="./marked-$rank-${1-main}.local"
  c++ -O3 -std=c++17 $mode "$flags" -DCUT_CHAIN_RANK="$rank" -DMARKED_LIMIT="$limit" cut-chain-fast.cpp -o "$exe"
  if [ "${1-}" = audit ]; then "$exe" 1000000000 - all-orders
  else "$exe" 1000000000
  fi
done
