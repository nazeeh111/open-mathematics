# Size and shape of a nontrivial minimum directed cut

Let T be a smallest counterexample and write κ for its vertex connectivity. If a minimum directed arc cut of size λ has two nonsingleton shores, then

$$3\lambda\ \ge\ 5\kappa.$$

Equality forces the bipartite graph of backward arcs to be a disjoint union of copies of the three-arm tree with arm lengths 1, 2, 2. In particular, at λ=5 it must be a single such tree. This narrows a counterexample search without assuming that T is regular.

**Shore sizes.** Write A,B for the shores and count the λ arcs from B into A. Every indegree and outdegree is at least λ, by the singleton cuts. For s=|A| the sum of the indegrees on A is exactly s(s−1)/2+λ. This is at least sλ, giving (s−1)(s−2λ)≥0. The outdegree sum on B gives the same bound there. Thus each nonsingleton shore has at least 2λ vertices.

Let r be the matching number of the bipartite graph F of backward arcs, omitting isolated vertices. By König's bipartite matching theorem there is a vertex cover of size r. Since r≤λ and both shores have at least 2λ vertices, deleting the cover leaves vertices of both shores and removes every backward arc. Hence r≥κ.

**Edge count per component.** In the [oriented line graph](minimum-arc-cut.md) of F, every vertex has an incoming neighbor, since a minimum-cut backward arc must have a two-edge shortcut in a counterexample. Each connected component therefore contains a directed cycle in its line graph. For a component of matching number t=1 this requires at least three edges. For t=2 it requires at least four: a connected three-edge bipartite graph whose line graph contains a cycle is a star. For t≥3 there are at least 2t vertices, hence at least 2t−1 edges by connectedness. Each bound is at least 5t/3. Summation gives 3λ≥5r≥5κ.

For equality each component has t=3, six vertices, five edges and a perfect matching. Its line graph has a directed cycle, so the tree cannot be a path. To see the remaining shape directly, contract its three matching edges. The contracted tree is a three-vertex path. If the two edges incident to its middle vertex were attached to opposite endpoints of the corresponding matching edge, the uncontracted tree would be a path. Thus they attach to the same endpoint. This gives precisely the three-arm tree with lengths 1, 2, 2. At λ=5 the inequalities force r=κ=3 by the [two-separator theorem](separator-two-complete.md).

Up to reversing all arcs, let y in B be the center of one such component and a₀,a₁,a₂ its neighbors in A. The three arcs at y must form a directed triangle in the line graph, since each of the two extended leaf edges is pendant there. Hence the aᵢ are cyclic in A. If the additional tails are b₀ and b₁ with bᵢ → aᵢ, then bᵢ → y is forced: the only possible shortcut on bᵢ → aᵢ runs through y. At λ=5 this leaves two choices for the orientation between b₀ and b₁ after choosing the cyclic order of the aᵢ.

## Every two-nonsingleton-shore cut

The counting argument gives a bound for every such partition, even when a singleton cut is smaller. In a strong tournament with no decreasing reversal, let λ* minimize the number of B-to-A arcs over partitions with both shores of size at least two. Its semidegrees are at least four and κ≥3 by the earlier descent theorems.

If the smaller shore has size s≤κ, then λ*≥sκ−s(s−1)/2, by the degree sum on that shore. For 2≤s≤κ this is at least 2κ−1≥5κ/3. Equality at κ=3,s=2 is impossible because the semidegrees are at least four. If s>κ both shores have at least four vertices, so moving a twin across the cut in either direction still leaves both shores nonsingleton. The shortcut argument applies to this constrained minimum. Any cover of fewer than κ vertices also leaves both shores nonempty. Thus the component proof again gives 3λ*≥5κ. In either case the bound holds for every partition into nonsingleton shores, since all have at least λ* backward arcs.

**Consequence.** Every strong tournament admitting a partition into two nonsingleton shores with at most five backward arcs has a decreasing reversal. Otherwise the bound would force κ=3 and λ*=5. A shore of size two or three cannot meet the semidegree-four bound with only five incoming (respectively outgoing) arcs: the sum of the corresponding degrees is s(s−1)/2+5 < 4s. Hence the equality classification applies and the backward arcs form the double-extended star described above. The [five-edge pattern certificate](five-fork.md) gives a strict decrease on one of its five arcs. The argument does not exclude a cut of size four or five isolating a single vertex.

**Score-sequence test.** In a strong tournament on n vertices, let d₁≤⋯≤dₙ be its outdegrees. For a set B of k vertices the number of arcs from B to its complement is the sum of their outdegrees minus k(k−1)/2. The minimum over all B of that size is therefore the sum of the k smallest degrees minus k(k−1)/2. If this number is at most five for any 2≤k≤n−2, every strong realization of that score sequence has a decreasing reversal. In a counterexample every such prefix excess must also be at least ⌈5κ/3⌉. This test uses only the degree list; it needs no cycle enumeration.
