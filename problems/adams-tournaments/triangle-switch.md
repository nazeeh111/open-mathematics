# A necessary local minimum at fixed scores

Let K be a directed triangle in T and T′ the tournament obtained by reversing all three of its edges. This preserves every vertex outdegree. Let dₑ(T) denote the change in the total cycle count when just edge e is reversed, with e regarded as an unordered pair when comparing the two tournaments. Write Q(T,K) for the number of simple cycles using exactly two of the three edges. Then

$$C(T')-C(T)=\sum_{e\in K} d_e(T)+Q(T,K)+Q(T',K)+3.$$

In particular a counterexample must be a strict local minimum under *every* reversal of a directed triangle in its score class. The increase at each such switch must be at least three. Conversely, finding a cyclic triangle whose switch increases the total by at most two certifies some strictly decreasing single edge of that triangle. This applies to every nontransitive tournament maximizing the total within its score class. The maximizer has a directed triangle, and switching it stays in the same class. An isomorphism from T′ to either T or its converse is also sufficient, since global reversal preserves the cycle total.

**Proof.** Freeze all arcs outside the three distinguished edges. Count cycles using none, exactly one, exactly two, or all three. The first count is constant. A cycle using exactly one triangle edge depends only on that edge's orientation, even if it visits the third vertex. Its contribution to the full switch difference is therefore exactly its contribution to the sum of the three individual changes. The cycle using all three edges contributes zero to the full difference and −3 to that sum.

Two edges of K in a simple cycle must occur consecutively since they share a vertex. In either cyclic orientation of K, every pair is oriented as a directed path. Flipping just one of a pair makes them both enter or both leave the common vertex. It can only destroy cycles using that pair. The sum of the three single changes therefore contains −2Q(T,K) from the two-edge cycles. In the full switch their change is Q(T′,K)−Q(T,K). Combining all four counts gives the formula.

There is also a comparison for each edge separately. Let Qₑ(T,K) restrict Q(T,K) to cycles using e. The contributions from cycles with only that distinguished edge cancel between the two opposite cyclic orientations, giving

$$d_e(T)+d_e(T')=-2-Q_e(T,K)-Q_e(T',K).$$

Thus if all three edges of a triangle have nonnegative changes, all three become strictly decreasing at the opposite cyclic orientation. The general problem still includes strict local minima under triangle switches.
