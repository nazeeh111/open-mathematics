# Exhausting the residual partner graph

The [order-eight side bound](four-side-exact.md) reduces the excess search to histories that visit every pair. At any assignment, draw i→j if man i has yet to meet the current partner of j. After commuting the pending cut to the front of the continuation, all remaining arcs must be used.

Every next rotation follows a directed cycle. It permutes partner columns within a strongly connected component and deletes the newly used edges. The initial component partition can therefore only refine: its contracted graph remains acyclic under these operations. An unused edge between two different components can never be used. Reject that state.

In a nontrivial component each man must move again. His final partner must be one of the currently unused women in that component, since a partnership cannot return. The resulting final assignment is a perfect matching of unused edges. Failure of the bipartite matching test rules out saturation.

For components on at most four men, the program decides whether every remaining edge can be used. Pad smaller components with isolated couples. For each possible next cycle, permute the partner columns and delete the diagonal. The number of edges decreases strictly, and the empty graph succeeds. Among the 4,096 labeled graphs on four couples, **812** admit complete exhaustion. A separate check started from the identity, generated no-return histories on absolute partner labels and recovered exactly the same 812 sets of used edges. This decision tests partner coverage; the enclosing search also enforces the cut-chain constraints.

Replay from the problem directory:

```sh
python3 saturation-small.py | diff - saturation-small.txt
python3 saturation-check.py
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=9 -DCUT_CHAIN_SATURATION cut-chain-fast.cpp -o saturation-nine.local
./saturation-nine.local 10000000 | diff - saturation-nine.txt
```

The rank-nine control closed 3,580,239 prefixes and scored 202,051 saturated words, with maximum 268. Independently selecting the cost-56 words from the 602,204-word unrestricted archive reproduced the complete histogram. Generate that archive as in the [size-sixteen splice replay](rank-nine-splice.md), then run `python3 saturation-histogram.py rank-nine-words.local.txt | diff - saturation-nine-control.txt`.

At rank eight a capped search combined the residual graph test with covers, internal participation room and directional side bounds. Of 2,415,149 side-table queries, 2,415,132 excluded an excess. The search reached its ten-million-prefix cap before scoring a complete history, so the rank-eight maximum is still open. [Search output](saturation-eight-pilot.txt) · [Side-table counts](saturation-eight-counts.txt)

```sh
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=8 -DCUT_CHAIN_SATURATION -DCUT_CHAIN_COVERS -DCUT_CHAIN_FAST_INTERNAL_ROOM -DCUT_CHAIN_SIDE_CAP -DCUT_CHAIN_DIRECTIONAL_RANK cut-chain-fast.cpp -o saturation-eight.local
./saturation-eight.local 10000000
```
