# Partitioning a longer cut-chain search

For a fixed chain rank, every completed history passes through exactly one selected prefix at advance depth d. The [optional partition](cut-chain-shard.hpp) hashes that prefix's chronological cycle codes and pending pair masks into an unsigned 64-bit integer with fixed wraparound arithmetic. Shard i of N keeps the subtree precisely when its residue is i. Hash collisions put additional subtrees in one shard and do not lose or duplicate any. The usual symmetry and cost tests otherwise remain unchanged. If a shard is too large, its two children under modulus 2N have residues i and i+N; completed sibling shards do not require a repeat.

All selected shards must finish to give an exhaustive result. Prefixes above depth d recur in the per-shard node counters. The histograms of completed words, in contrast, add directly. On the rank-ten control, four independently run shards reproduced all 39,947 completed words, every count frequency, and the 268 maximum. [Control output](shard-control.txt).

```sh
c++ -O3 -std=c++17 -DCUT_CHAIN_SHARD_DEPTH=2 cut-chain-fast.cpp -o shard-control.local
for j in 0 1 2 3; do
  CUT_CHAIN_SHARD_INDEX="$j" CUT_CHAIN_SHARD_COUNT=4 ./shard-control.local 10000000
done > shard-control-replay.local
python3 shard-check.py rank-ten.txt shard-control-replay.local
```
