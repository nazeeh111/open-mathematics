# A four-coefficient side opposite another four

The two-unit prefix of a side with just one nonzero coefficient four has five ideals. After relabeling, the [prefix enumeration](four-side-prefixes.py) gives three records, of costs six, six and eight. The four men outside its rich pair of units still hold their original partners.

If the opposite side has coefficient four on those complementary units, its local history consumes at least one entire direction of cross edges and one perfect matching in the reverse direction. The [four-person edge-mask calculation](partial-cells.md) covers every such history. Thus at most a directed matching of two cross edges remains in this bin. Relabeling these two untouched units and their members permits us to allow 0→2 and 1→3. Such relabeling fixes the rich prefix. This construction includes the case in which the opposite side used more edges. Additional opposite-side coefficients can only delete further edges.

Start from the original prefix ideal records. The score is initially 16: five full ideals, triple counts 5,5,1,1 and coefficient sum four give 5+12+4−5. Subsequent events must have causal support on at least three units to preserve the pair coefficients. The [search](four-side-exact.cpp) uses the [fresh-cycle and ideal recurrence](six-side-exact.md), scores every prefix and rejects noncanonical orders of disjoint moves. All three cases completed at side budget 20. Their combined upper bound there is 76. The [checker](four-side-check.py) independently replays the reported words on explicit partner labels and enumerates the suffix subsets compatible with each initial ideal.

The six-coefficient calculation was also extended to budget 24 with 241,897,073 visited prefixes. The join intersects both score tables with the earlier budget, rank and quadrant bounds.

```sh
python3 four-side-prefixes.py > four-prefix.local.txt
c++ -O3 -std=c++17 four-side-exact.cpp -o four-side-exact.local
./four-side-exact.local 20 witnesses < four-prefix.local.txt | diff - four-side-witnesses.txt
python3 four-side-check.py four-prefix.local.txt four-side-witnesses.txt
c++ -O3 -std=c++17 six-side-exact.cpp -o six24.local
./six24.local 24 500000000 0 2 rank | diff - six-side-24-ranked.txt
python3 six-side-exact-check.py six-side-24-ranked.txt | diff - six-side-24-check.txt
python3 six-side-exact-join.py six-side-24-ranked.txt --quadrant --pure-four | diff - four-side-join.txt
```

The [joined bounds](four-side-join.txt) are 271, 274, 277 and 278 at cut ranks five through eight. All other ranks give at most 268. With at most 63 stable pairs, every rank gives at most 268. Thus any excess requires all 64 partnerships, and the unrestricted size-eight maximum lies between 268 and 278.
