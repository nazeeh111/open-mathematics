# A five-arc cut with two extended leaves

**Theorem.** Partition a tournament into A and B. Suppose the only arcs from B to A are

$$y\to a_0,\quad y\to a_1,\quad y\to a_2,\quad b_0\to a_0,\quad b_1\to a_1.$$

Assume that a₀ → a₁ → a₂ → a₀, b₀ → y, and b₁ → y. Either orientation of the edge between b₀ and b₁ is allowed. Then at least one of the five displayed arcs strictly reduces the total number of simple directed cycles when reversed. The dual statement follows by reversing the whole tournament.

For each of the five arcs, compute its change by reversing that arc alone. Call the sum of the five changes D. In the six-vertex core alone D is −14 when b₀ → b₁, and −12 in the opposite orientation.

## Exterior paths

As in the [four-edge argument](fork-pattern.md), group cycles by the set of maximal nonempty exterior paths between consecutive runs of terminal vertices. Within each group the exterior paths are distinguishable, their internal vertex orders are fixed, and their vertex sets are mutually disjoint. Cycles using no terminal have zero change. For a group with k paths, contract each path to a marked symbol. No two symbols can be consecutive in the compressed cycle. Each symbol has an incoming mask I and an outgoing mask J of permitted terminal neighbors. Masks with an empty side contribute nothing.

All exterior-to-exterior cross-edges point from A to B. An exterior path staying on A has I a nonempty subset of the three A-terminals and J equal to all B-terminals together with an arbitrary subset of A-terminals. A path staying on B has all A-terminals and any subset of B-terminals in I and a nonempty subset of B-terminals in J. A path crossing from A to B has a nonempty subset of A-terminals in I and a nonempty subset of B-terminals in J. No path can cross back.

For a given symbol, each counted cyclic word uses precisely one incoming and one outgoing adjacency. Hence the contribution to D is separately linear in the indicator vectors of its two masks. Split an A-only symbol into the sum of its possibilities with a single incoming terminal. Split a B-only symbol by its outgoing terminal and a crossing symbol by both. Expanding all symbols in this manner expresses the original group's change as a sum over elementary patterns. There are 24 elementary A-only mask pairs, 24 B-only, and 9 crossing. Permuting the names of the symbols preserves the count, so it suffices to test multisets drawn from this list of 57. Distinct occurrences in a multiset remain distinct symbols.

For k ≥ 5 at most one terminal-to-terminal edge occurs in a cycle, since at most six terminals can occur, and k of their successors are marked symbols. A newly created cycle would need both the newly reversed A-to-B edge and a separate B-to-A edge to return across the cut. All such return edges are direct terminal edges. Thus no group with k ≥ 5 can contribute positively.

## Finite comparison

The following maxima are taken over all elementary patterns at each run count, using the signed sum D. Both independent programs reproduce the [full transcript](five-fork.txt).

| Runs | Multisets | Maximum, b₀ → b₁ | Maximum, b₁ → b₀ |
|---:|---:|---:|---:|
| 0 | 1 | −14 | −12 |
| 1 | 57 | −4 | −4 |
| 2 | 1,653 | 0 | 0 |
| 3 | 32,509 | 0 | 0 |
| 4 | 487,635 | 0 | 0 |

The [first program](five-fork.cpp) constructs the graph on terminals and marked symbols and counts all simple cycles visiting every symbol. When k > 0, it roots the cycle at the first symbol, counts every permitted closure after all symbols have appeared, and extends through unused vertices. For k = 0 it roots each cycle at its least terminal. It recomputes the counts for each of the five reversals individually. A compressed cycle with only one symbol and one terminal uses no terminal edge, so its contribution to D vanishes.

The [second program](five-fork-orders.cpp) instead enumerates all terminal orders and the gaps occupied by symbols, giving a cyclic word rooted just after symbol zero. A word whose required direct edges are present is lost once for each exceptional edge it uses. A word becomes possible under a single reversal precisely if exactly one required direct edge is absent, the missing edge is the reverse of an exceptional edge, and the word does not also require the original arc. The program filters these signed terms by the incoming and outgoing masks of each symbol.

Every nonempty exterior group is nonpositive, and the actual core contributes the strictly negative first row. Therefore D < 0, as claimed. The argument applies without requiring the cut to be minimum.

```sh
c++ -O3 -std=c++17 five-fork.cpp -o five-fork.local
./five-fork.local > five-fork-replay.local
diff -u five-fork.txt five-fork-replay.local
c++ -O3 -std=c++17 five-fork-orders.cpp -o five-fork-orders.local
./five-fork-orders.local | diff - five-fork.txt
```

[Lean verification scope](lean/five-fork.md) covers the core, one- and two-run patterns, and the exclusion of gains at five or more runs.
