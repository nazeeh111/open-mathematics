# Seven-round chains from ordered XOR schedules and intercalate trades

**The largest stable-matching count in this family is 268.** The canonical XOR profile attains it. The threshold check covered 435 inequivalent chains and visited 135,897 search nodes. The 240 deletions from the 30 seeds occupy 15 of these classes. All 26,880 one-trade deletions were included. Among profiles where some pair’s two one-based ranks fail to sum to nine, the exact maximum is **248**. The [additional search](gap-trade-outside.txt) visited 339,899 nodes with the noncomplementarity check at leaves. Its [verifier](gap-trade-verify.py) checked the recorded genuine rank discrepancy and counted all stable bijections for the attaining profile.

The [threshold search](gap-trade.cpp) takes the 30 normalized orderings of the eight XOR symbols used by the [size-eight schedule search](schedules/README.md) and all 3,360 labeled tables obtained by one intercalate trade from these representatives. An intercalate trade exchanges the two symbols throughout a two-by-two Latin subsquare. Each table gives eight seven-round chains by omitting one round. For each such chain, the [gap reduction](gap-search.md) covers arbitrary complete strict rankings that retain all its rounds as stable in the specified dominance order. Each missing partnership independently takes one of eight common insertion positions or is demoted on both lists.

To merge equivalent chains, identify the women with the men via the chain's first matching. The seven rounds become permutations on eight labels. Independent relabeling on each shore acts by simultaneous conjugation on these normalized permutations. Choose a root label and number the labels in breadth-first order, visiting the images under the seven permutations in round order. The generated group is transitive. In fact its orbits would give components of a seven-regular bipartite graph on eight vertices per shore, and each component would require at least seven vertices on each shore. Thus each choice of the root gives a complete encoding. Take the lexicographically smallest encoding across the eight roots. Two encodings agree precisely when the normalized permutations are simultaneously conjugate. Taking the minimum also across the reversed chain of inverse matchings accounts for swapping the shores. Swapping the shores reverses their preference directions in the round convention and preserves stability and distinctness.

For every equivalence class, the program runs the unary and binary gap-constraint search. It prunes a branch when at most 268 potentially stable bijections remain. On finding 269 or more it prints the complete round schedule, omitted round and eight gap values for direct replay. A row ending in zero records that the threshold search found no excess. Its other columns give the class index, numbers of seed and trade deletions represented, largest witness count of a generating Latin table, candidate pool after consistency pruning, and number of search nodes. A generating table's count can differ from the maximum for its seven-round chain.

Reproduce the [run](gap-trade.txt) from the problem directory with

```sh
c++ -std=c++17 -O3 gap-trade.cpp -o gap-trade.local
./gap-trade.local > gap-trade-replay.local
cmp gap-trade.txt gap-trade-replay.local
./gap-trade.local outside > gap-trade-outside.local
cmp gap-trade-outside.txt gap-trade-outside.local
python3 gap-trade-verify.py
```
