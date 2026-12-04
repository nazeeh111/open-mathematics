# Polygonal facets with a common vertex

**Theorem.** Let every nontriangular facet of a convex 3-polytope contain a common vertex u. If the polytope has at most 26 vertices, it admits a vertex-only tetrahedralization with a Hamiltonian path in its face-adjacency graph. At any order, the same conclusion holds if fanning the nontriangular facets from u gives a boundary triangulation with Hamiltonian dual. The number of polygonal facets and their sizes are unrestricted.

Write K for the triangulated sphere obtained by those fans and G for its cubic plane dual. Call a vertex p compatible if every triangle of every true facet through p contains p. For a compatible p, coning the triangles missing p to p triangulates the polytope. Indeed, rays from p through interior points exit on those triangles. Distinct cones meet along common faces, and their face-adjacency graph is G after deleting the boundary vertices of the dual face for p. Call p good if this deletion leaves a spanning path. The center u is compatible. Any incompatible vertex belongs to a nontriangular facet through u and therefore neighbors u in K.

## Hamiltonian boundary dual

A Hamiltonian cycle in G partitions its dual faces into two sets, corresponding to vertex sets A and B of K. On each side the chords dissect a disk, and adjacency across the chords makes its regions an induced tree in K. Both trees have at least two vertices. Otherwise all off-cycle edges of the simple cubic G form a noncrossing perfect matching on one side. A noncrossing perfect matching of cyclically ordered vertices contains a consecutive matched pair, giving a second edge parallel to a cycle edge. Every leaf of either tree is good. Its region has one chord and one interval of the Hamiltonian cycle on its boundary, so the complementary interval traverses all remaining vertices.

If any leaf is compatible the cone construction applies. Otherwise put u in A. Every leaf of A neighbors u and every such edge is in the induced tree A. A vertex at distance at least two from u would have a descendant leaf at distance at least two, so every vertex of A except u is a leaf. Each such leaf is incompatible and thus belongs to a true facet through u.

Let I consist of the vertices distinct from u sharing no true facet with u. We have I contained in B. The original edges with endpoints in I form a subgraph of the induced tree on B, hence a forest, possibly disconnected or empty. Every true facet missing u is triangular. The [forest criterion for the cone base](../descent/inner-forest.md) now gives a tetrahedralization with a Hamiltonian dual path. This proves the assertion at arbitrary order when G is Hamiltonian.

## Finite bound

Keep u and repeatedly delete degree-three vertices different from u until there is a tetrahedron or all remaining vertices other than u have degree at least four. At each step the new facet is the triangle through the three neighbors. A surviving old facet loses at most the deleted corner, so every surviving nontriangular facet still contains u. Each deletion can be reversed using the [degree-three restoration with coplanar facets allowed](../construction.md).

A tetrahedron is immediate. If all remaining facets are triangular, the [simplicial bound](../catalogue/README.md) applies. Otherwise the fan diagonals increase the degree of u by at least one, even if u has true degree three. Thus K has minimum degree at least four. Its dual G is simple, cubic and 3-connected, and has no triangular faces. A nonfacial triangle would need attachments on both sides at all three vertices by 3-connectivity, impossible in a cubic graph. Hence G is triangle-free. Its order for m remaining vertices is 2m−4, at most 48 when m is at most 26.

The preceding argument covers Hamiltonian G. For a non-Hamiltonian G the [verified face-deletion certificates and external enumeration](catalogue/README.md) give a good p equal to u or nonadjacent to u in K. Such a p is compatible, and the cone construction and successive restorations prove the finite assertion. The same reasoning covers larger starting orders when the specified deletions reach 26 vertices.

The [quadrilateral-star argument](quadrilateral-star.md) obtains a compatible good apex in the Hamiltonian case by using the opposite corner of a quadrilateral. The forest argument allows facets of arbitrary size and may produce a mesh with several apices. These geometric deductions are written proofs. The finite non-Hamiltonian case also uses the linked computational certificates and the completeness of their source census.

Nazeeh Abdul-Hadi selected the universal vertex-only problem and required any proposed counterexample to exclude every tetrahedralization of its polytope. OpenAI Codex developed the common-vertex reduction and checked the degree-three clipping argument. The geometric theorem on this page has no Lean formalization.
