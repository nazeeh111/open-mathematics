# Joining exact-survivor tables with opposite-bin resource bounds

The [base run](paired-survivor.txt) joins the reviewed [exact-survivor side tables](rank-survivors.md). It uses the canonical representative excluding a six opposite a complementary coefficient at least four. At each cost and for each side, also take the minimum with the [single-bin score](partial-cells.md) for every opposite coefficient three or four. These inequalities share the same side score and so may be intersected independently. The resulting maxima at ranks 5 through 8 are respectively 277, 282, 285 and 286.

The separate chain option applies the [stronger representative condition](canonical-three.md). Where the original six's side has coefficient below three on the opposite group, that group's coefficient-three history on the other side must be the chain. Any violating nonpure vector pair is discarded. For a pure six/chain-three pair:

* On the six side, all men in the other group are untouched during the two-unit prefix, so their current wives have their original labels. Retain each of the eight possible singleton free directed cross edges in turn, erasing the other seven in the fresh-edge matrix. Take the maximum score over these possibilities.
* On the three side, retain precisely seven-cost two-unit prefixes. Remove all cross edges in the opposite six bin. Require zero local full cuts on the three's bin in its exact-rank signature.
* Recompute the first-future-event and rank-specific bounds with the restricted fresh-edge matrix and initial prefix. Both are valid on the same row, so take their minimum, then optimize over every admitted row and mask. These extra bounds enter only when the strengthened representative condition forces the chain.

Both evaluations check all 20 input hashes recorded in `rank-survivors-cache.local.json`. Use the [checkpoint-generation instructions](rank-survivors.md) to reconstruct that input, and build the [single-bin evaluator](partial-cells.md). The cutoff costs are unchanged from the exact-survivor computation. Source tables store scores by cost, vector, and opposite exhausted mask. The join visits all labeled compatible vector pairs and feasible cost splits, taking cumulative maxima over total rotation cost. For easier checking the output indexes stable-pair budget \(E\), equal to total rotation cost plus eight. A maximum of a relaxed join need not be realized by a market.

```sh
python3 paired-survivor.py | diff -u paired-survivor.txt -
python3 paired-survivor.py --chain | diff -u paired-survivor-chain.txt -
```

The [chain replay](paired-survivor-chain.txt) uses 12 restricted raw rows and gives the following upper bounds:

| Rank | \(E\le62\) | \(E\le63\) | \(E\le64\) |
|---:|---:|---:|---:|
| 5 | 264 | 266 | 275 |
| 6 | 265 | 267 | 279 |
| 7 | 267 | 271 | 280 |
| 8 | 267 | 272 | 281 |

At full budget each maximizing relaxed tuple has side costs 28 on the three-chain and 20 on the six. Combined with the separate bounds at ranks below five and above eight, this gives \(268\le M(8)\le281\). The gap from 269 through 281 remains. The computational proof uses normalization and the cited cut-order and small-market bounds; it has no Lean verification.
