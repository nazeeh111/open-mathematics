# Every simplicial convex 3-polytope through 27 vertices

**Theorem.** Every simplicial convex 3-polytope with at most 27 vertices has a vertex-only tetrahedralization whose triangular-face adjacency dual has a Hamiltonian path. Nonfacial coplanarities are allowed. This extends the [26-vertex bound](README.md).

Only order 27 requires a proof. Cut along separating triangles made of true edges until every piece is either a tetrahedron or a 4-connected spherical triangulation. A nonfacial triangular edge cycle bounds a full triangular plane section: restrict one supporting plane exposing each edge to the triangle plane, and intersect the three inward halfplanes. Cutting it produces two smaller convex simplicial pieces. A 3-vertex cut of a maximal planar graph on more than four vertices is a separating triangle, as follows by considering the triangulated face boundaries on either side of the separator. Alternatively the three separating vertices bound a triangular face on each side after completing each component: the cyclic neighbor link around each separator vertex must meet the other two to disconnect its neighbors, forcing all three edges. Iterating gives a tree of pieces. The original vertex count is three plus the sum of (piece size minus three), since joining across a seam identifies exactly three vertices.

If there is a cut, no two pieces can both have at least 16 vertices: they alone would contribute at least 26 to that sum, whereas 27−3=24. Root at a largest piece. It has at most 26 vertices, so has a Hamiltonian mesh by the previous bound. Every other piece has at most 15 vertices. The [marked triangular attachment theorem](../gluing/boundary-splice.md) applies for every incoming facet and every pair needed by the host. Attach them in tree order. The old host may use any number of apices.

If there is no cut, the dual of the 27-vertex simplicial polytope is a cubic planar polyhedral graph on 50 nodes with cyclic edge connectivity at least four. A nontrivial three-edge cut would correspond to a nonfacial triangle in the primal. A Hamiltonian boundary cycle gives a Hamiltonian vertex mesh by [facet deletion and coning](../facet-path.md). McKay lists 126 non-Hamiltonian graphs of this order and connectivity. For every record the [order-27 checker](order27-paths.py) verifies a cyclically incident set of facets whose deletion leaves a spanning path, yielding a Hamiltonian cone from the corresponding primal vertex. This establishes the prime case. The completeness of McKay's external enumeration is a dependency. [McKay, cyclically 4-connected cubic plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html)

Run from the problem directory with the pinned graph file:

~~~sh
curl -fsSLo /tmp/nonham50c4.pc https://users.cecs.anu.edu.au/~bdm/data/nonham50c4.pc
python3 catalogue/order27-paths.py /tmp/nonham50c4.pc
~~~

The 433 verified face deletions also ensure that for each prospective fan center in each of the 126 records some good primal apex equals that center or is nonadjacent to it. This additional statement concerns the listed prime graphs. Extending the one-polygon theorem through 27 for all nonprime hulls would require control of flat facets across seams.

[Lean 4.19 replay](../lean/README.md) checks the facial walk and spanning complement path for all 433 certificates by kernel reduction. The catalogue completeness, geometry and chamber attachment proof remain external to that verification.

Nazeeh Abdul-Hadi selected the vertex-only problem and set the all-mesh counterexample criterion. OpenAI Codex developed the marked attachment reduction, the order-27 argument and the certificate checks. The unrestricted question remains open.
