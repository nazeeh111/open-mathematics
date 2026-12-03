# Size sixteen with arbitrary high-cut-rank quadrants

**The exact maximum in this enlarged size-sixteen family is 195,472.** Across 752,228 input records the boundary calculation found 4,009 distinct layer vectors and 42 undominated vectors. The largest rearrangement upper bound is 195,472, attained by the canonical construction. [Computed result](rank-nine-splice.txt).

Use the four-block construction of the [mixed splice calculation](splice-catalog.md). Each of the four eight-person blocks may independently use any normalized history whose cut lattice has rank at least nine, or any block in the [previous catalog](braid-splice.md). Both time directions and all permitted middle pairings and labels are allowed.

The [rank-nine enumeration](cut-chain-search.md) recovers all such high-rank histories up to independent labeling and commuting disjoint advances. These operations preserve the cardinality-sorted boundary vectors used in the splice estimate. Choosing the shorter exterior portion by reversing the history is harmless because both time directions enter the catalog. The [converter](rank-splice-words.py) extracts the male support of every rotation, including cycles longer than two.

Reproduce the comparison from this directory with the following commands. The second input command regenerates all 38 high Latin representatives and all 48 insertion histories.

```sh
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=9 cut-chain-fast.cpp -o rank-nine-export.local
./rank-nine-export.local 20000000 rank-nine-words.local.txt | diff - cut-chain-nine.txt
c++ -O3 -std=c++17 schedules/search.cpp -o tables.local
c++ -O3 -std=c++17 splice-catalog.cpp -o splice-catalog.local
(./tables.local --tables && python3 splice-histories.py && cat braid-splice-histories.txt && python3 rank-splice-words.py rank-nine-words.local.txt) | ./splice-catalog.local | diff - rank-nine-splice.txt
```
