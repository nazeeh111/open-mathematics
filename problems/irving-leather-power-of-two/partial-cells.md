# Partial cross-cell exclusions at a marked cut

**The unrestricted order-eight upper bound remains 311.** Both refinements retain the ceiling of 268 for profiles with at most 58 stable pairs. Conditioning on the opposite cell improves eight entries of the earlier budget table, including 282 at both 60 and 61 stable pairs (previously 283 and 285). The separate coefficient-six balance test improves fourteen entries, including 295 at 63 stable pairs (previously 298). The full-coordinate/permanent test by itself reproduced 311 before the conditional six-person caps were added. [Single-cell replay](partial-cells.txt) · [Balance replay](partial-cells-balance.txt) · [Comparison table](refined-four.txt)

The four marked swaps in the order-eight calculation partition the men into units of size two. The two-unit coefficient on an outward side is the number of nonempty ideals supported on a specified pair of units. An edge that occurs before the cut is unavailable after the cut once the two sets of women are identified through its four swaps. [Four-swap counting argument](sparse-upper.md) · [Earlier cross-cell calculation](refined-four.md)

For units $A$ and $B$, write $A_i,B_i$ for their members, with $i=0,1$. Enumerate every no-return outward cycle history on the four men that avoids giving a man his marked partner's woman. Record its used cross edges and coefficient. Transport the women's labels by the central swaps and take inclusion-minimal edge sets at each coefficient. The results are:

* At coefficient three there are two minimal sets. For parity $e=0$ or $1$, they consist of all $A_i B_{i\mathbin{\mathrm{xor}}e}$ and $B_i A_{i\mathbin{\mathrm{xor}}e}$. The first symbol denotes the man and the second denotes the woman.
* At coefficient four there are four minimal sets. They contain all four edges in one direction, plus a perfect matching of either parity in the reverse direction.

The six-person consequences are exact bounds for three-unit outward histories. If the opposite side has coefficient three on a distinguished pair of the three units, the full coordinate on these six people is at most **20**. An opposite coefficient four gives at most **15**. For reference the earlier three-unit bound without this condition was 38. The local masks above are equivalent under simultaneous relabelings of men and initial women within units; for coefficient four also allow the two distinguished unit names to exchange places. Thus it is enough to run the [six-person continuation enumeration](cut-six.md) with one additional forbidden mask for each coefficient and zero score floor. The two runs retain six and three undominated tables respectively. Their full-coordinate maxima are attained by local histories. The order-eight calculation uses each table as an upper bound and takes no position on whether independent histories on the two sides can all be realized together. [Coefficient-three tables](partial-cells-six3.txt) · [Coefficient-four tables](partial-cells-six4.txt)

For an order-eight prefix the original unit of each current wife is known. A man who has remained at his starting matching holds himself in the initial labeling. A man who moved within a two-unit block must hold a woman from the other unit. Within each of the two relevant units the code permits both assignments of labels to its two women, fixing any label whose original man has yet to move. It transports each minimal opposite mask to the current columns. A masked edge that is already recorded as used in these cross cells rules out the assignment. Every remaining model bans its mask for the entire continuation. The simulator counts terminal assignments by permanents and conditions all prefix ideals on a common first future rotation. It maximizes over admissible labelings, including the empty continuation, and bounds the full coordinate.

For each triple containing the distinguished pair, intersect the number of completions with the corresponding six-person table. The known three pair coefficients must be bounded by the three pair entries of a table. The common cost and disjoint-active-men dynamic program from the [refined computation](refined-four.md) combines these triple caps. A marked pair can be selected for conditioning independently of any other rich pair: every such score is an upper bound, so their minimum and the previous score bound the side. This uses one selected cell at a time and avoids a Cartesian product of simultaneous mask assignments. The driver applies these additional tests at inherited-factor levels zero through four and retains the previous bounds at higher levels.

A separate balance check concerns coefficient six. For every local history realizing six, its earliest pair of incomparable swaps has cost four including both swaps, by the direct enumeration in `partial-cells-balance.py`. Replacing the two original marks on these units by the two local swaps yields another four-cut. If the larger side costs $L$ and the smaller $s$, the new head is strictly larger than $s$ and the new tail costs at least $L-4$. Thus on a most-balanced cut with $L-s>4$ the larger outward side cannot have coefficient six. The independent balance replay applies that single additional admissibility test to the existing cut driver while preserving its original source. [Balance replay](partial-cells-balance.txt)

The [directional capacity screen](partial-cells-flow.py) is an additional finite check. For each pair of opposite local coefficients enumerate the ordered counts of free directed cross edges and retain maximal count pairs. An inherited set of $f$ missing perfect matchings requires $2f$ edges at each row unit and each column unit. For each choice of the six directed capacity pairs and each subset $I$ of row units, the sum, over column units $j$, of $\min(2f,\sum_{i\in I} c_{ij})$ must be at least $2f|I|$. Failing this test for every choice excludes the pair of coefficient vectors. At level four this eliminates 540 of 4,404 labeled vector pairs surviving the previous aggregate-capacity screen; the other five positive levels tested had no additional exclusions. The directional screen was tested independently. [Counts](partial-cells-flow.txt)

## Reproduction

Build the prerequisites in [the refined computation](refined-four.md), then run from this folder:

```sh
c++ -O3 -std=c++17 partial-cells-six.cpp -o partial-cells-six.local
./partial-cells-six.local 3 24 > partial-cells-six3-replay.local
./partial-cells-six.local 4 24 > partial-cells-six4-replay.local
diff -u partial-cells-six3.txt partial-cells-six3-replay.local
diff -u partial-cells-six4.txt partial-cells-six4-replay.local
c++ -O3 -std=c++17 partial-cells.cpp -o partial-cells-joint.local
python3 partial-cells.py > partial-cells-replay.local
diff -u partial-cells.txt partial-cells-replay.local
python3 partial-cells-balance.py > partial-cells-balance-replay.local
diff -u partial-cells-balance.txt partial-cells-balance-replay.local
python3 partial-cells-flow.py > partial-cells-flow-replay.local
diff -u partial-cells-flow.txt partial-cells-flow-replay.local
```
