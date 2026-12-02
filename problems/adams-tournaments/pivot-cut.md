# Reversing an edge at a specified vertex

Delete a vertex x from a tournament and write R for the remaining tournament. For vertices i ≠ j of R let Pᵢⱼ count its simple directed paths from i to j, including the direct edge when present. Put zeros on the diagonal. Let X be the out-neighbors of x and Y its in-neighbors. Removing x from a cycle containing it leaves one path from X to Y. Closing that path at x in turn fixes its rotation uniquely. Thus the number of cycles through x is

$$f(X)=\sum_{i\in X,\ j\in Y}P_{ij}.$$

The other cycles are fixed throughout all changes to arcs incident with x. Reversing the arc joining x to i toggles membership of i in X. This gives all incident reversal differences from one path matrix on a smaller tournament. For cycles of a specified length L use paths of length L−2.

## A mixed extension of any arc-transitive tournament

Suppose R has at least three vertices and its automorphisms act transitively on arcs. Extend it by x arbitrarily with both X and Y nonempty. **Every vertex in the smaller of X and Y gives an incident reversal that strictly decreases each cycle length from 3 through |R|+1.** If the two sizes agree either side works.

Fix the path length h in [1, |R|−1]. Arc transitivity implies vertex transitivity here: every vertex is an arc endpoint, and transitivity on arcs makes every tail have the same outdegree and every head the same indegree. A source or sink would force a star of arcs all incident with it, impossible for a tournament of this order. Thus all vertices occur as tails. The path matrix therefore has constant row sum and constant column sum, which agree by counting all its entries. Flow leaving X consequently equals flow entering X. Also all unordered pairs are equivalent, so there is one constant bₕ = Pᵢⱼ + Pⱼᵢ for distinct i,j. A directed Hamilton path exists by insertion, and its initial segment of length h shows bₕ > 0. Hence the cycle count through x at this length is precisely bₕ |X| |Y| / 2. Moving a vertex from the smaller side of size a to the larger side of size b changes their product by a−b−1 < 0. The same reversal works at every length. In particular it works with Paley bases of arbitrary field order q ≡ 3 mod 4. The statement concerns the mixed extension, regardless of the open descent question on the base itself.

For a general path matrix with zero diagonal this dependence only on side size can be recognized without group theory. Equality of cut values at all singletons forces equal row sums. Equality at all two-element sets then forces constant unordered pair sums by subtracting the pair's cut from the sum of its singleton cuts. Conversely these two conditions give equal row and column sums (both equal half the total pair-sum per vertex) and yield the product formula above.

## A sufficient matrix test

For the all-length matrix P on a vertex-transitive base put S=P+Pᵀ. Suppose zᵀSz < 0 for every nonzero real vector z whose entries sum to zero. Then every mixed extension admits a decreasing reversal incident with x. To prove this, write w for the zero-one indicator of X and p for its mean. The cut is wᵀP1 − wᵀSw/2. Because S has zero diagonal it is affine in each coordinate separately. Its coefficient vector at w is g=P1−Sw. If all flips are nondecreasing then gᵢ ≤ 0 on X and gᵢ ≥ 0 on Y, implying (w−p1)ᵀg ≤ 0. But P1 and S1 are constant vectors, so (w−p1)ᵀg = −(w−p1)ᵀS(w−p1) > 0. This contradiction proves the test. For arc-transitive R the restricted matrix acts as multiplication by −b where b is the sum of the bₕ.

## Why an arbitrary pivot does not suffice

In the eight-vertex example in [the direct verifier](pivot_fixtures.py), vertex 7 occurs on 48 cycles. Reversing its edges to vertices 0 through 6 gives total changes 17, 0, 0, 7, 25, 51, 1, respectively. The base is strongly connected. Thus a positive local minimum of the path cut can occur in a strong base. Reversing the edge between 0 and 6 instead removes a net 62 of the 93 cycles. This rules out an induction requiring incidence with every specified cyclic vertex.

A second fixture tests the strategy of weighting each edge by the number of original cycles containing it. Equivalently, choose uniformly among pairs of a cycle and one of its edges. On the nine-vertex fixture there are 28 cycles and 140 such pairs. The sum of changes is +20, giving mean +1/7. The direct verifier deletes each edge before reversing it to calculate its original cycle weight.

The [two-endpoint identity](endpoint-weights.md) expresses an individual difference as a weighted comparison of shortcuts and return triangles using path counts on two vertex deletions.

To reproduce the fixture discovery, compile `pivot_search.cpp` and `cycle_weight.cpp` separately with `c++ -O3 -std=c++17` and run each executable without arguments. Both searches stop on their first obstruction. Run `python3 pivot_fixtures.py` to check the fixed examples by recounting cycles.
