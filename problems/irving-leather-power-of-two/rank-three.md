# Full-cut ranks three and four

**At order eight a normalized market with full-cut lattice of rank three has at most 261 stable matchings. At rank four it has at most 266.** Together with the lower-rank bounds, any normalized market reaching 268 must have rank at least five. The baseline bounds below use at-most cut counts. The final calculation uses the exact number of surviving cuts.

Rank counts strict advances along a maximal chain from least to greatest, so a rank-three chain consists of four full cuts. Use the [distributive full-cut lattice](cut-lattice.md). An interval here means a lattice interval, which counts intermediate full cuts. Its realization as a marked boundary history uses the initial marked swaps followed by outward exchanges, as in [the two-cut proof](two-cuts.md).

## Outward signatures

Cut at a middle element of a maximal chain. A rank-three chain has side intervals of ranks one and two. At rank four the middle has two rank-two side intervals. A full cut in one marked history is exactly a lattice element in that side interval: a rotation at or before the middle layer is weakly at or before the corresponding middle swap for each of its men, and a full antichain covers all men. This correspondence also holds in the reverse direction.

The rank-one interval consists of its initial and final cut. For each noninitial cut, record the set $K$ of original units whose marks differ from the initial ones. There are three rank-one signature sizes, 2, 3 and 4. A rank-two interval is a three-element chain or a square: by finite distributive-lattice representation it is the ideal lattice of a two-element chain or of a two-element antichain. For the chain, record $K_1\subseteq K_2$. Monotonicity holds on each man's rotation chain, so a changed mark cannot reappear. The six possible ordered size signatures are $22,23,24,33,34,44$, allowing equal masks when sizes agree. For the square, the two atoms change disjoint sets. Otherwise a man advancing in both atoms would also advance in their coordinatewise meet, contradicting that their meet is the initial cut. Each changes at least two marks. The atom masks are consequently complementary pairs and their join changes all four. Denote this seventh signature by $D$. The program enumerates every labeled mask consistent with each description.

## Bounding a marked interval

Write $H(T)$ for the number of outward ideals supported on units $T$. Let $v_D=H(D)-1$ for a two-unit set $D$. Force a nonempty subset $S$ of the initial swaps to be included. A noninitial cut survives in the normalized remaining interval exactly when $S\subseteq K$: otherwise at least one of its shared original marks has been removed. The initial cut is always removed. There are at most two survivors, including in the square case because its two atom masks are disjoint. Bound $\sum_{T\supseteq S}H(T)$ by the width-three, at-most-one-cut, or at-most-two-cut estimate according as zero, one, or two cuts survive. The cost budget increases by two for each original mark not forced into the ideal.

In particular the number of cuts strictly in the outward side is the number of masks equal to the full unit set. Every full-live suffix of the two-unit prefix inherits that upper bound on its number of cuts. This chooses the same three tables for the full coordinate and for the full-live part of its continuation bound.

For a proper set $T$, its width-$|T|$ antichains correspond bijectively to the noninitial cuts changing exactly $T$. Extend one by adjoining the initial marks outside $T$, or recover the local antichain by deleting those marks. If $T$ is a pair, the [four-person enumeration](two-cuts-check.txt) gives its allowed coefficients from this multiplicity: $0,1,2,3$ for zero, $3,4$ for one and $6$ for two. For a triple occurring zero times the six-person width-two bound applies. Other triples use the unrestricted [six-person boundary tables](six-exact.txt).

The remaining integer optimization is the one in [the two-cut proof](two-cuts.md). It imposes the forced-subset inequalities for every singleton, pair and triple, the full-coordinate bound, the common cost and disjoint-participant triple bound, and the compatibility conditions of complementary sides. The exact bounds at each budget for markets with at most two cuts are computed first from the one-cut table and the two possible orientations at two cuts; the first output line lists them at costs zero through 56. A larger eight-person input table during this preliminary step is safe because the full-live and full-coordinate entries are subsequently capped by their applicable one-cut or width-three bounds. Equal keys are pruned only if both upper coordinates (full count and triple sum) are dominated. Canonical relabeling is used only to maximize the score over possible mask choices, with the original labels restored for the opposite-side tests.

One rank-one side with $k$ changed original marks costs at least $2k$. On a rank-two chain of signatures $a,b$ the first advance contributes at least $a$ fresh swap events and the second contributes at least $\max(2,b-a)$ additional ones. The square has the same lower bound of eight participations. Costs on both sides sum to at most 48. The maxima below range over all such pairs of costs and both labeled coefficient vectors. Maximizing over independent possible masks may enlarge a bound.

### Rank 3 conditional ceilings

| First side | 22 | 23 | 24 | 33 | 34 | 44 | D |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 247 | 243 | 251 | 237 | 250 | 255 | 240 |
| 3 | 244 | 241 | 252 | 240 | 253 | 257 | 244 |
| 4 | 252 | 251 | 260 | 249 | 260 | 264 | 251 |

### Rank 4 conditional ceilings

| First side | 22 | 23 | 24 | 33 | 34 | 44 | D |
|---|---:|---:|---:|---:|---:|---:|---:|
| 22 | 260 | 249 | 262 | 244 | 260 | 264 | 233 |
| 23 | 249 | 242 | 254 | 241 | 254 | 257 | 244 |
| 24 | 262 | 254 | 268 | 252 | 268 | 272 | 257 |
| 33 | 244 | 241 | 252 | 240 | 253 | 257 | 244 |
| 34 | 260 | 254 | 268 | 253 | 269 | 273 | 260 |
| 44 | 264 | 257 | 272 | 257 | 273 | 277 | 264 |
| D | 233 | 244 | 257 | 244 | 260 | 264 | 248 |

The baseline 277 entry is a relaxation at two outward costs of 24. It supplies no preference profile or excess matching count. The [replay](rank-three.txt) gives the maximizing costs for every entry.

## Reproduction

Build the prerequisites in [the two-cut report](two-cuts.md) and use the archived one-cut and unrestricted budget tables. Run from this folder:

```sh
python3 rank-three.py | diff -u rank-three.txt -
python3 rank-three.py --budgets | diff -u rank-three-budgets.txt -
```

[Results by stable-pair budget](rank-three-budgets.txt). The exact-cardinality bounds follow below.

## Exact surviving cuts

The additional option `--exact-survivors` uses exact-cardinality bounds for the forced marked interval. If a nonempty set \(S\) of initial marks is forced and the first surviving full cut has changed mask \(K\), each original mark in \(K\setminus S\) is still present in its strict head. Consequently the head costs at least \(2(|K|-|S|)\). For one surviving cut, maximize the two ordinary head scores over admissible head and tail costs subject to this head minimum. For two survivors with changed sets \(K\subseteq L\), the number of changed swaps between the survivors is at least \(\max(2,|L|-|K|)\) and at most \(|L|\). For the atom-to-top interval of a diamond exactly two swaps change. Use the two-cut calculation restricted to these possibilities, imposing the above head minimum on at least one outer end. Finally take cumulative maxima over total cost. Prefixes inside the residual full-live bound still use the at-most tables because removal of additional rotations can destroy surviving cuts.

The exact-cardinality calculation builds its input one- and two-cut tables from the original side scores before updating the middle scores. Its additional conditions do not require any fixed relationship between head costs across different forced sets.

The [exact-survivor replay](rank-three-exact.txt) gives **261 for rank three and 266 for rank four**. The largest rank-four entry occurs for signatures 24/24 at costs 24 and 24. The four signature pairs that exceeded 268 in the baseline are bounded by 264 (24/44), 261 (34/34), 262 (34/44), and 265 (44/44). At stable-pair budgets 60 through 64 the rank-four ceilings are 245, 245, 255, 256, and 266. The rank-three and rank-four classifications do not bound higher-rank profiles.

```sh
python3 rank-three.py --exact-survivors --budgets | diff -u rank-three-exact.txt -
```
