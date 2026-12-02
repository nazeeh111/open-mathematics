# Conditioning both sides of a four-swap cut

**The resulting unrestricted upper bound at size eight is 311. At most 59 stable pairs give at most 267 matchings after tightening the width-three ceiling to 252.** These improve the [balanced-cut bounds](balanced-four.md). [Final budget table](refined-four-width.txt) · [Exact costs before the width improvement](refined-four-exact.txt) · [Rounded-cost replay](refined-four.txt).

A two-unit prefix uses the four participants of a pair of marked units. At its end a man who has moved must hold a wife from the other unit. His two same-unit partners were both visited at the central cut and no partner can return. A man who has stayed holds his original wife. Hence at every prefix endpoint one can recover the original unit of the wife in each column of the fresh-partner matrix. Remove all entries whose row and column have the same original unit. If the opposite prefix on a pair of units has six nonempty ideals, the [four-man enumeration](paired-resources.py) shows it has used all eight cross-unit edges there. Delete these edges as well. Disjointness of two-unit supports at a row ensures the exhausted cells form a matching of units. [Code and standalone 335 calculation](cross-cells.py) · [Results](cross-cells.txt).

## First remaining rotation

For a chosen two-unit prefix, fix the support X of the first subsequent rotation in the full history. The empty suffix is treated separately. Each prefix ideal J has a live set L. Ideals above J omitting that rotation can only use men in L outside X, since a later move of an X-participant depends on the first move. Their residual budget drops by the size of X, which was spent in the full history. Ideals including the rotation require X contained in L. After it the number of possible ideals is bounded by the market cap on |L| participants at the reduced budget. Independently each such ideal yields a distinct assignment whose changed participants Y include X and lie in L. Summing fresh-permutation counts on such Y with |Y| at most the original budget gives another bound. Take the lesser bound for inclusion, add the bound for omission, sum over J, then maximize over feasible first supports and the empty suffix. This order uses the same first rotation for every prefix ideal.

## Six-person triple costs

For a marked triple T, charge prefix changes made by men whose two-unit causal support lies inside T. If such a man changed partners t times, his t new partners plus the two partners from his own unit cannot be fresh. Hence t is at most six minus his number of fresh partners. The code uses this bound or a one-unit relaxation of it. Other deletions from the fresh matrix can increase the estimate. Add the triple-specific suffix cost from the disjoint-support calculation and intersect with the table for the resulting cost, capped at the absolute maximum 24. The main calculation uses the frontier for each integer cost. A separate grid rounds the cost up to the next multiple of four and gives the same unrestricted bound. The exact-cost calculation also excludes 269 matchings at 59 stable pairs. Each frontier bounds the full coordinate given the three observed two-unit ideal counts.

## Reproduction

Run the [balanced-cut prerequisites](balanced-four.md) and the commands below from this directory. The full table computation can take several minutes per high budget. Python 3.10+ and a C++17 compiler suffice.

```sh
c++ -O3 -std=c++17 cut-block.cpp -o six-reduced.local
for c in $(seq 0 24); do
  ./six-reduced.local 6 3 proper 0 "$c" | awk -v c="$c" '{print c, $0}'
done > six-cost-frontiers-replay.local
python3 six-cost-grid.py six-cost-frontiers-replay.local | diff - six-cost-grid.txt
c++ -O3 -std=c++17 sparse-budget.cpp -o missing-budget-first.local
diff -u six-cost-frontiers.txt six-cost-frontiers-replay.local
python3 sparse-width3.py 252 | diff - sparse-width3-252.txt
python3 refined-four.py six-cost-frontiers.txt 252 | diff - refined-four-width.txt
python3 refined-four.py six-cost-frontiers.txt | diff - refined-four-exact.txt
python3 refined-four.py | diff - refined-four.txt
```

The computer-assisted bounds use the same small-market and degree inputs as the [underlying sparse-market proof](sparse-upper.md). Lean checks the [cut convolution](lean/FourCut.md) and [missing-factor arithmetic](lean/MissingFactors.md). The enumeration and induction over budgets run outside Lean.

## Remaining most-balanced cuts

For a hypothetical excess choose a four-swap cut maximizing the smaller outward cost. The [split calculation](split-obstructions.py) applies the cost- and width-conditioned side bounds to each split separately. The [output](split-obstructions.txt) lists all 35 remaining pairs of side costs across the five possible values 60 through 64 of the stable-pair count. For 60 stable pairs the smaller side must cost 18, 19, 20, 21 or 22. At 64 stable pairs it must cost 12, 14, or an integer from 16 through 24. The per-split bound in parentheses uses the most-balanced cut alone. Intersecting with the separate earliest-cut bound still gives the unrestricted ceiling of 311. The rows retain necessary conditions and may include unrealizable histories.

Run `python3 split-obstructions.py | diff - split-obstructions.txt` after the [six-person factor calculation](six-flow.md). The [partial-cell test](partial-cells.md) further constrains local triples using the actual shape of some opposite histories.
