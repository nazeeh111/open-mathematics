# A necessary local minimum at fixed scores

Let K be a directed triangle in T and T′ the tournament obtained by reversing all three of its edges. This preserves every vertex outdegree. Let dₑ(T) denote the change in the total cycle count when just edge e is reversed, with e regarded as an unordered pair when comparing the two tournaments. Write Q(T,K) for the number of simple cycles using exactly two of the three edges. Then

$$C(T')-C(T)=\sum_{e\in K} d_e(T)+Q(T,K)+Q(T',K)+3.$$

In particular a counterexample must be a strict local minimum under *every* reversal of a directed triangle in its score class. The increase at each such switch must be at least three. Conversely, finding a cyclic triangle whose switch increases the total by at most two certifies some strictly decreasing single edge of that triangle. This applies to every nontransitive tournament maximizing the total within its score class. The maximizer has a directed triangle, and switching it stays in the same class. An isomorphism from T′ to either T or its converse is also sufficient, since global reversal preserves the cycle total.

**Proof.** Freeze all arcs outside the three distinguished edges. Count cycles using none, exactly one, exactly two, or all three. The first count is constant. A cycle using exactly one triangle edge depends only on that edge's orientation, even if it visits the third vertex. Its contribution to the full switch difference is therefore exactly its contribution to the sum of the three individual changes. The cycle using all three edges contributes zero to the full difference and −3 to that sum.

Two edges of K in a simple cycle must occur consecutively since they share a vertex. In either cyclic orientation of K, every pair is oriented as a directed path. Flipping just one of a pair makes them both enter or both leave the common vertex. It can only destroy cycles using that pair. The sum of the three single changes therefore contains −2Q(T,K) from the two-edge cycles. In the full switch their change is Q(T′,K)−Q(T,K). Combining all four counts gives the formula.

There is also a comparison for each edge separately. Let Qₑ(T,K) restrict Q(T,K) to cycles using e. The contributions from cycles with only that distinguished edge cancel between the two opposite cyclic orientations, giving

$$d_e(T)+d_e(T')=-2-Q_e(T,K)-Q_e(T',K).$$

Thus if all three edges of a triangle have nonnegative changes, all three become strictly decreasing at the opposite cyclic orientation. The general problem still includes strict local minima under triangle switches.

## All eight orientations of a directed triangle

Let $C(B)$ count cycles after reversing the subset $B$ of the original three cyclically oriented arcs, and put $d_i=C(\{i\})-C(\varnothing)$. For each pair $i,j$ of these arcs, write their common vertex as $v$ and their other endpoints as $u,w$. Let $s_{ij}$ count all positive-length simple paths between $u$ and $w$, in either direction, in $T-v$. Then the entire table has the quadratic formula
$$C(B)=C(\varnothing)+\sum_{i\in B} d_i+\sum_{\{i,j\}\subseteq B}s_{ij}.$$
Every $s_{ij}$ is at least one. For a count restricted to length $L$, the same formula uses the corresponding singleton changes and paths of length $L-2$.

To prove it, hold the third arc fixed and take the mixed difference in the bits for $i,j$ (value at 11 plus value at 00 minus values at 10 and 01). A cycle using at most one of these edges cancels. The two edges fit together as a path in states 00 and 11, once in either direction, and cannot be used together in 10 or 01. Closing the path requires exactly one simple path between its endpoints avoiding $v$. Hence the mixed difference is $s_{ij}$. This sum is independent of the third bit: the third edge joins $u,w$, and the only simple endpoint path using it is the direct edge, counted once in either orientation. Thus all mixed differences are constant. Adding the marginal changes one arc at a time gives the formula.

**Consequence for the full conjecture.** A nontransitive tournament has a decreasing single reversal if and only if it has a directed triangle on which some reorientation of the three arcs decreases the total. Indeed any improving block move must include an improving singleton by the formula. Conversely an improving edge must have a two-step return: if it has none, the reversed edge has no shortcut in the reversed tournament, so the [endpoint injection](structure.md) shows that reversing back weakly decreases every length. A return locates the required triangle. In particular, if a tournament were a counterexample, on each directed triangle its current orientation would minimize the total among **all eight** choices, and every two-edge or three-edge move there would raise the total by at least one or three respectively. This equivalence supplies a test on directed triples but still requires finding an improving triple in every nontransitive tournament.

The [direct enumeration](triangle_switch.py) checks all eight values at every length on every labelled five-vertex tournament with a marked directed triangle.

Lean 4 verifies the double-flip lower bound over the cycle-pattern list in [TriangleSwitch.lean](lean/TriangleSwitch.lean), alongside the three-flip comparison. The identification of its mixed coefficients with graph path counts and the equivalence for tournaments are justified above.
