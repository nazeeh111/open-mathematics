# How a degree-five insertion changes the best pulling cone

For a simplicial convex 3-polytope P let cᵥ(P) be the minimum number of vertex-disjoint paths covering the dual cells of its cone from v, counting a singleton as one path. Write μ(P) for the minimum over apices and b(P) for the corresponding path-cover number of the **full boundary triangle dual**. These numbers measure pulling tetrahedralizations. A value μ(P)>1 still allows a Hamiltonian tetrahedralization with several apices.

**Averaging over all vertices.** If P has n vertices and its boundary triangles have a cover by p paths, orient each path. Deleting the triangles incident to v leaves a cover of the cone dual from v by the surviving contiguous intervals. The sum of the sizes of these induced covers over v is exactly

> p(n−3) + (2n−4−p) = np + 2n−4−4p.

Indeed each original starting triangle remains a start for n−3 apices. Each oriented step F→G produces exactly one new start when F disappears and G survives, since the adjacent triangles have exactly one vertex in F outside G. There are 2n−4 boundary triangles, so there are 2n−4−p steps.

It follows that μ(P)≤b(P)+1. In fact at least four different apices have an induced cover with at most p+1 paths: if there are k such apices, every cover is nonempty, so the sum is at least k+(n−k)(p+2), forcing k≥4. In the other direction, append the triangles at any fixed v as one path along their link cycle to obtain b(P)≤cᵥ(P)+1. Thus |b(P)−μ(P)|≤1.

## Insertion at an old five-sided cap

Let P be obtained by adding x to Q, let all vertices be in general position, and suppose x has degree five in P. For every surviving vertex v,

> |cᵥ(P) − cᵥ(Q)| ≤ 1.

To see the finite graph change, label the old visible triangles 012,023,034. The new triangles are x01,x12,x23,x34,x40. Their five rim sides carry the possible connections to the fixed exterior dual. On each side discard the triangles containing v before comparing the two small graphs. The [finite-state checker](cone-cover-change.py) gives the following maximum increases. Here deletion means the same comparison in reverse.

| Position of v | Insertion | Deletion |
| --- | ---: | ---: |
| Outside the five cap corners | 1 | 1 |
| Fan center 0 | 1 | 1 |
| Fan diagonal endpoint 2 or 3 | 1 | 1 |
| Fan ear 1 or 4 | 1 | 0 |

For completeness, restrict a spanning linear forest of the old cone dual to the exterior and retain its edges. Each used port abuts an endpoint slot of an exterior path. When such a path has two used ports, it pairs them; all pairs are disjoint. This includes two contacts through the same singleton exterior cell. Contracting each such exterior path gives a matching on port labels for testing cycles. Exterior paths with one contact have a free end, and those with no contact make no demand on the patch. Enumerate the subset of used old ports, their possible partial matchings, and all subsets of interior edges completing an acyclic graph of maximum degree two. For the target graph also allow any subset of those old port contacts to be dropped. The number of paths in a spanning linear forest equals its vertex count minus its edge count, so the change is the new-minus-old count of local vertices minus the change in selected interior and port edges. Maximizing the old edge count and then maximizing the new edge count for each fixed exterior state gives an upper bound valid for every original cover. The displayed bounds arise from fewer than 150 exterior states per comparison. In the ear case, the separate geometric insertion lemma lifts a path while allowing a non-pulling mesh. [Rim insertion proof](pentagon-rim.md)

**Optimizing over apices.** For a degree-five insertion one has

> −2 ≤ μ(P) − μ(Q) ≤ 1.

The upper bound uses an optimal apex of Q and the unit bound for that same vertex. The lower bound is −1 whenever an optimal apex of P is a surviving old vertex. The exceptional possibility is the new apex x. Its cone dual is the part of the old boundary missing the three visible triangles. Adding those three as one path gives b(Q)≤cₓ(P)+1. Boundary averaging gives μ(Q)≤cₓ(P)+2, proving the remaining case.

The upper bound +1 is attained. The [degree-five witness](deletion84-witness.json) deletes vertex 6 from the [84-vertex pulling obstruction](../hard-instance/) and certifies a Hamiltonian cone at surviving vertex 30. Reinserting vertex 6 destroys every successful pulling cone. Thus μ goes from 1 to exactly 2, and each formerly successful apex then has cover number exactly 2. The broken four-patch obstruction and the witness path are verified in the [geometric deletion calculation](deletion84.py).

**Restrictions on a possible decrease by two.** The witness above has no bearing on sharpness of the opposite bound. A decrease by two would require x to be the unique optimal apex of P. Put p=cₓ(P). If an optimal x-cone cover has an endpoint at the exterior triangle across a rim side of either leaf triangle of the old three-triangle fan, append the visible three-triangle path there. This proves b(Q)≤p and rules out a decrease by two. Four of the five rim sides are on leaf triangles. Also, with n vertices in Q the averaging formula applied to the cover of at most p+1 paths gives μ(Q)≤p+1 whenever 4p+8>n.

In the usual obstruction built from k fragments on pairwise disjoint sets of primal vertices, all three changed old facets contain the same fan center. Hence they can delete triangles of at most one fragment. The x-cone retains at least k−1 full fragments, each demanding an endpoint, so cₓ(P)≥⌈(k−1)/2⌉ for this particular construction. Repeating the same fragments supplies their original lower bound even at the new apex. Sharpness of the optimized decrease by two is unresolved here.

Nazeeh Abdul-Hadi specified the universal vertex-only question and required a counterexample to exclude every tetrahedralization. OpenAI Codex derived the averaging identity, the fixed-apex bounds, their consequences for optimized pulling, and checked the finite graph states. These results are outside the Lean verification of the universal question.
