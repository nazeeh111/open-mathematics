# A decreasing reversal in a round tournament

**Partial theorem.** Suppose a tournament has a cyclic ordering in which each vertex beats a consecutive run of vertices immediately following it (the run may be empty). If the tournament contains a directed cycle, some single reversal strictly decreases the total simple directed cycle count. In fact the reversal weakly decreases the count at each length. No novelty is claimed for this special case.

## Comparison at a single edge

Let `u → v` be an edge with no vertex `x` satisfying `u → x → v`. Away from the two endpoints, every out-neighbor of `u` is an out-neighbor of `v`, and every in-neighbor of `v` is an in-neighbor of `u`. Each newly created cycle uses the reversed edge. Start immediately after that edge and write the rest as `u, x₁, …, xₖ, v`, with `k ≥ 1`. Keeping the ordered interior vertices gives the path `v, x₁, …, xₖ, u` in the original tournament. Close it with `u → v`. This injects created cycles into destroyed cycles length by length, since starting just after the distinguished edge fixes rotation uniquely. If `v → w → u` for some `w`, the destroyed triangle through `w` lies outside the image since there are no created triangles.

## Finding such an edge

Pass to a strongly connected component containing a cycle. Cycles lie within components, and reversing an internal edge cannot create a cycle crossing components, since the original condensation is acyclic and its intercomponent arcs are unchanged. Restricting the cyclic order to this component preserves the consecutive-run property. Every vertex here has an out-neighbor and therefore beats its immediate successor.

For an adjacent pair `u, v` in that restricted cyclic order, suppose `u → x → v`. Starting just after `x`, the order encounters `u` before `v` because `v` immediately follows `u`. The consecutive run of out-neighbors of `x` reaches `v`, hence includes `u`, a contradiction. Thus every adjacent pair qualifies for the injection. If an adjacent pair has no `v → w → u` either, all external vertices have identical relations to its endpoints. Consequently `outdegree(u) = outdegree(v) + 1` inside the component. This equality cannot hold at every adjacent pair around the circle, since summing gives zero equal to the component order. At least one pair therefore supplies the required strict inequality.

The class contains strongly connected examples of every odd order `2k+1 ≥ 3`, obtained by directing each vertex toward its next `k` cyclic successors. The argument requires an appropriate order. It gives no way to find a decreasing reversal when every arc has a two-edge shortcut.

For a concrete obstruction to the edge criterion, orient the seven residues modulo 7 by the differences in `{1,2,4}`. For each allowed difference `d`, the edge from `i` to `i+d` has the shortcut through `i+4d`, since both steps have difference `4d` modulo 7 and multiplication by 4 permutes the allowed set. This shows exactly where the criterion stops, even at order seven.
