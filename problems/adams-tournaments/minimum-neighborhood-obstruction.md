# A minimum-outdegree vertex can have no decreasing incident reversal

Take three blocks in cyclic order O → B → H → O, with every cross-edge as indicated. Let O be the tournament on residues modulo 7 with forward steps 1,2,3. Let B and H be transitive chains of sizes four and nine, ordered increasingly. Globally, the vertices are 0,…,6 in O, 7,…,10 in B and 11,…,19 in H. Choose x = 19.

Each vertex of O beats three others in its block and four in B, so has degree 7. The last vertex of B still beats all nine vertices of H. Every vertex of H beats the seven in O, and x has no further outgoing edge. Thus x has positive minimum outdegree 7. Every reversal incident with x weakly increases the total simple-cycle count. The seven changes at its outgoing edges are all +175,689,010. The four changes at the edges from B are all positive. Within H the change is positive for predecessors 11,…,17 and zero for 18. An edge elsewhere does supply descent, with a net reduction of 7,281,169,631 cycles on reversing 0 → 1. The fixture disproves the proposed rule requiring descent at every positive minimum-outdegree vertex. The tournament conjecture only requires one decreasing edge anywhere.

## Complete certificate

The [endpoint checker](minimum-neighborhood-verify.cpp) builds the labeled tournament and its converse. It counts simple paths of positive length from x to every other vertex in both orientations, giving both directions in the original tournament. For each nonempty subset S of vertices other than x and endpoint j in S, let D(S,j) be the path count using exactly S after x. A singleton contributes the indicator for x → j. Otherwise sum D(S minus j,i) over i in the smaller subset with i → j. Summing over S gives P(x,j). For an arc u → v, precisely P(u,v)−1 cycles are created and P(v,u) cycles destroyed. Cycles avoiding the arc cancel, and rooting the remaining cycles at the arc removes every rotation multiplicity. Signed 64-bit arithmetic suffices as the endpoint count is bounded by the number of ordered subsets of eighteen vertices. The output gives gained, lost, and net counts at all nineteen incident edges and at the separate decreasing edge. [Exact transcript](minimum-neighborhood-obstruction.txt)

## Why the construction works

Delete x, leaving a chain of m = 8 vertices in H. For a block T let hₜ(k) count ordered lists of k disjoint nonempty directed paths of T, allowing unused vertices and putting hₜ(0) = 1. For a transitive chain on m vertices this equals the number of assignments to k named nonempty runs or to an unused set. Inclusion-exclusion gives

$$h_H(k)=\sum_{j=0}^k(-1)^j{ k\choose j}(k+1-j)^m.$$

Within a path of the reduced tournament, maximal visits to the blocks follow their cyclic order. Thus counts with endpoints in specified blocks are products of the corresponding path tuple counts, summed over the number of runs. For example, a path starting and ending in O with k visits each to B and H uses k+1 runs in O. The [pivot cut identity](pivot-cut.md) says that the sum of changes at all seven outgoing edges of x equals the number of nontrivial O-to-O paths minus the number of O-to-B and O-to-H paths. Each path contains at most four visits to B. As a linear combination of h_H(k), k = 0,…,4, the coefficient at k = 4 is

$$h_B(4)\bigl(h_O(5)-h_O(4)\bigr)=24(35280-34608)>0.$$

Indeed, the O-to-O terms at k = 4 use five O runs, the O-to-H terms four, and a path from O ending in B would require a fifth B run. The smaller k terms grow at most as fast as 4ᵐ, whereas h_H(4) has leading term 5ᵐ. Translation on O makes the seven outgoing changes equal. This explains the change of sign when the homogeneous chain grows.

The [block calculation](minimum-neighborhood-obstruction.py) enumerates distinct-vertex words in O and B, cutting at every backward step and optionally at any forward step. This gives the path tuple counts, also refined by initial and final vertex for the edges from B. It independently reproduces the outgoing and B-edge changes from the run products. For an edge from an earlier vertex of H to x, exchanging the two endpoint labels injects every destroyed cycle containing that edge into a created cycle. A surviving path after removing the edge starts at x and ends at the earlier vertex. Its first step leaves H, and any penultimate vertex inside H precedes the earlier endpoint, so the exchange preserves both endpoint adjacencies. The complete numeric comparison is in the endpoint transcript.

```sh
c++ -O3 -std=c++17 minimum-neighborhood-verify.cpp -o minimum-neighborhood-verify.local
./minimum-neighborhood-verify.local | diff - minimum-neighborhood-obstruction.txt
python3 minimum-neighborhood-obstruction.py
```
