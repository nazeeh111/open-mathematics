# Seven interior edges suffice for Hamiltonian tetrahedralization

**Theorem (computer-assisted).** If a simplicial convex 3-polytope $P$ on $n$ vertices has a vertex-only tetrahedralization with at most $n+4$ cells, it has a vertex-only tetrahedralization whose triangular-face adjacency dual has a Hamiltonian path. The two meshes may differ. In particular, every simplicial counterexample would require at least $n+5$ tetrahedra in **every** vertex-only mesh and have maximum vertex degree at most $n-9$.

Every vertex is on the boundary, so the cell count is $t=n-3+r$, where $r$ is both the number of interior mesh edges and the cycle rank of the cell dual. A pulling from a vertex of degree $d$ has $n-1-d$ interior edges, giving the degree consequence. The [six-edge theorem](six-edges.md) handles $r\le6$. We prove the assertion for $r=7$.

## Reduction to a small deficit

Cut at the dual bridges. The interface triangles are full sections and the chamber ranks sum to seven. If at least two chambers have positive rank, the [corridor argument](seven-corridor.md) gives a Hamiltonian tetrahedralization. If a single chamber has rank seven, all other chambers are single tetrahedra. A Hamiltonian mesh on this chamber extends through all of them by [triangular-section restoration](../descent/tree.md). We may therefore assume the cell dual is bridgeless.

The seven link circles of interior edges form a basis of its binary cycle space. Call their primal edges axes. Each internal face contains an axis, since its dual edge is on some cycle and hence on a basis cycle. Every tetrahedron has dual degree two, three or four. Let $b_3,b_4$ count the last two types. Suppress maximal runs of degree-two nodes to links between branches; let $m$ be the number of links and $z$ the number with no degree-two nodes. Then $b_3+2b_4=12$ and $2m=3b_3+4b_4$.

Apply the [chord shortening](chord-shortening.md). Its reduced boundary is a simplicial sphere. A Hamiltonian boundary cycle lifts, and [facet deletion and coning](../facet-path.md) turn it into the desired mesh of $P$. If the reduced order is at most 48, the [bridgeless catalogue test](../catalogue/bridgeless-seven.md) gives this cycle. It excludes all 83,870 relevant non-Hamiltonian records through order 48, forbidding facet completions that force a bridge. If a shortening consumes an interior edge instead, the ordinary six-edge chain exclusion applies.

Otherwise the even reduced order is at least 50. Let $s$ be the number of links contributing just one column after shortening. The reduced number of facets equals $b_3+4(m-z)-2s$. Substitution gives the bound
$$
 b_4+2z-b_3+s\le5.
$$
Using only the number of **original** one-column runs on the left gives a possibly weaker bound that still holds. Both conventions are indicated where the subsidiary proofs use them.

## Exhaustion of local configurations

For each branch tetrahedron let $j$ be the number of its triangular faces containing at least two axes. A face counted this way joins two branch cells. Hence a degree-three tetrahedron costs at least $j-1$ units in $b_4+2z-b_3$, and a degree-four one costs at least $1+j$. Direct branch adjacencies whose face contains just one axis each account for another two units beyond these costs. All costs are nonnegative.

| Dual degree | Interior edges within the tetrahedron | $j$ | Local cost |
| ---: | --- | ---: | ---: |
| 3 | Two incident edges | 1 | 0 |
| 3 | Three spokes with one common end | 3 | 2 |
| 4 | Two opposite edges | 0 | 1 |
| 4 | All three edges of a triangle | 1 | 2 |
| 4 | A path of three edges | 2 | 3 |
| 4 | A triangle and one pendant edge | 3 | 4 |
| 4 | A four-cycle, or five or six edges | 4 | 5 |

The table follows by counting pairs in the four triangular faces. [Lean checks all 64 choices of interior edges and the deficit arithmetic](../lean/SevenEdgeCases.lean). At degree three all axes meet the vertex off the boundary face. At degree four the axes must meet all four faces. A tetrahedron containing an axis triangle has a neighboring cell containing that same triangle; its cost is at least two. The deficit thus excludes triangle-plus-pendant and five- or six-axis cells. It forces any triangle-axis cell to be paired with a second cell having exactly the same three axes and no others.

The remaining alternatives exhaust the table:

1. If all tetrahedra have dual degree at most three, the [subcubic proof and exhaustive incidence check](subcubic-seven.md) yield either a path through the given cells or a Hamiltonian boundary cycle.
2. If every cell has at most two axes, the [window and pinch tree argument](pinch-tree.md) gives a Hamiltonian boundary cycle. It includes direct contacts with no intervening degree-two cell.
3. A paired triangle of axes or a four-cycle of axes gives a Hamiltonian boundary cycle by the [central-cell constructions](seven-events.md). A tetrahedron whose axes form a three-edge path gives either the desired cell path or a Hamiltonian boundary cycle by the [path-shaped case](path-event.md).
4. In every remaining case all degree-four cells have just two opposite axes, at least one such cell occurs, and at least one degree-three cell has three spokes. A pinch costs one and a three-spoke center costs two, so there are at most two centers. The [single and separated center calculation](single-star.md) proves the assertion when there is one center or the two centers are nonadjacent. If the two centers share a face, the [adjacent-center table](double-star.md) gives a spanning boundary cycle. These calculations treat the orientations and contacts on the actual edges of the boundary triangles.

This proves the theorem. The known seven-edge meshes with non-Hamiltonian **boundary** duals show why the six-edge boundary-cycle theorem alone does not deliver this conclusion. On an explicit family all smallest meshes also fail the **cell** path test, and a single additional cell attains the Hamiltonian optimum. [Sharp boundary examples](../catalogue/seven-family.md) · [All-mesh size comparison](../catalogue/minimum-family.md)

A separate [complete order-50 test](../catalogue/order50.md) strengthens the boundary-cycle result for a bridgeless ball with at most 50 triangles on its boundary. The seven-edge existence proof above only needs the through-48 test.

There is also a sufficient condition of unbounded rank. When all branch cells belong to windows, opposite-edge pinches or isolated three-spoke centers separated along their axis circles by positive runs, the boundary has a Hamiltonian cycle. There is no limit on the number of these events. [Recursive construction](single-star.md#an-unbounded-rank-consequence)

## Scope and replay

The argument applies to simplicial hulls without a generic-position assumption. The [one-quadrilateral extension](one-quad-seven.md) gives the same mesh-size guarantee when exactly one facet is a quadrilateral and the rest are triangles. The unrestricted convex-polytope conjecture remains unresolved, including at larger interior-edge counts on simplicial hulls. Nazeeh Abdul-Hadi selected the universal question, required exclusion of every allowed mesh for a counterexample, and specified reproducible and formal checks. OpenAI Codex developed the case reductions, candidate searches, proofs and implementations.

Each linked proof supplies its own replay instructions. Catalogue completeness is external. Lean checks the local tetrahedron table, the deficit arithmetic, the [one- and two-center contact closures](../lean/StarContacts.lean), the earlier strip recurrence and the gain inequality; the complete geometry, case classification and seven-edge theorem are outside Lean. The [fixed-coordinate shortening lemma](geometric-kernel.md) and [exact cell-dual contraction](cell-path-kernel.md) also give smaller tests for larger ranks, independently of the seven-edge conclusion.

To replay the new formal parts, run in the problem directory with Lean 4.19.0 on PATH.

```sh
build=$(mktemp -d)
lean lean/SevenEdgeCases.lean
lean -o "$build/CactusPorts.olean" lean/CactusPorts.lean
LEAN_PATH="$build" lean lean/StarContacts.lean
```
