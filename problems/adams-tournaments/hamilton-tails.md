# A common reversal for counts above every length threshold

For a tournament T on n vertices with a Hamilton cycle, put H_j(T) equal to the number of simple directed cycles of length at least j, counted up to rotation. **For every such tournament through order nine there exists a single edge whose reversal strictly decreases H_j for every j from 3 through n.** The threshold j=n tests just Hamilton cycles; j=3 gives the original count. Equivalently this one edge strictly decreases every nonzero nonnegative weighted count whose weight is nondecreasing with cycle length, by writing the weights as a nonnegative combination of threshold indicators. The universal common-edge assertion above order nine remains open in this investigation.

## Exact finite coverage

The [census](hamilton-descent.cpp) starts with the one-vertex tournament, adds a vertex with every possible out-neighborhood, and keeps one graph per [canonical adjacency key](tournament_canonical.hpp) at each order. Deleting one vertex from any tournament gives a smaller graph in the preceding list up to relabeling. The key is a complete adjacency word minimized among orderings selected by isomorphism-invariant cells, so equal keys identify isomorphic graphs. For each possible start it grows every simple directed path once, recording the number of paths by start, end, and number of vertices. For an arc u → v at length s≥3 the reversal change is the number of s-vertex paths from u to v minus the number from v to u. Closing each path at the distinguished edge counts each affected cycle once. The Hamilton cycle count is obtained by summing the return paths of size n over the arcs and dividing by n. Suffix sums of the length changes then check every threshold on each fixed edge.

The 191,536 isomorphism classes of order nine include 178,133 with a Hamilton cycle. All passed the simultaneous threshold test. The [transcript](hamilton-descent.txt) gives every smaller order and the minimum number of Hamilton-decreasing edges. The latter is two at each order from five through nine. A common edge for all thresholds need not decrease each individual length count.

## Sharp limitation on the number of choices

Take two forward chains A and B of sizes a,b≥2 and one vertex w, with w → A → B → w. Every directed cycle contains w followed by nonempty increasing subsequences of A and B. There are (2^a−1)(2^b−1) cycles and exactly one Hamilton cycle.

Only edges on that Hamilton cycle can strictly decrease its count. Reversing adjacent vertices within either chain simply interchanges their labels, so the Hamilton count is preserved. After reversing the arc from the last A vertex to the first B vertex, a Hamilton cycle still exists: start at w, visit all but the last A vertex, visit the first B vertex, visit the last A vertex, then the rest of B and w. This exhausts the Hamilton edges except w → first(A) and last(B) → w.

Reversing w → first(A) makes the first A vertex a source. All old cycles using that vertex disappear and no new cycle is created. There was such a cycle at every length from 3 through n, by choosing the remaining chain subsequences. Reversing last(B) → w makes the last B vertex a sink, with the same conclusion. Thus **exactly two edges** decrease the Hamilton count, and both decrease every individual length count strictly. This gives examples at every order n≥5 and rules out any universal guarantee of three Hamilton-decreasing edges even in a strong tournament.

More generally, if a Hamiltonian tournament has an arc that is the only edge directed from one shore of a cut to the other, reversing it decreases every H_j strictly. Every Hamilton cycle crosses that cut and is lost; no new cycle can use the reversed edge because all cross edges then point the same way. This gives an unbounded sufficient condition for simultaneous thresholds.

Reproduce the census and independent direct family recount from this directory:

```sh
c++ -O3 -std=c++17 hamilton-descent.cpp -o hamilton-descent.local
./hamilton-descent.local 9 | diff - hamilton-descent.txt
python3 hamilton-tail-check.py | diff - hamilton-tail-check.txt
```

[Direct recount](hamilton-tail-check.py) · [Recount output](hamilton-tail-check.txt)
