# Absorbing a piece across a triangular section

Let a triangle F made of three true edges cut a convex 3-polytope into a host and a child. Suppose the host has a Hamiltonian vertex tetrahedralization. At the host cell pF mark the two sides of F corresponding to its two used faces. At a path endpoint extend the used side to any pair; for a one-cell path choose any pair. There are two sufficient ways to preserve these contacts and the entire rest of the host traversal.

* A Hamiltonian cycle of the **true facet dual of the child** uses the marked pair at F.
* A Hamiltonian cycle of **some vertex tetrahedralization of the child** uses a different pair at its cell owning F.

Either condition also preserves a host Hamiltonian cycle. Which condition is used can depend on the host pair. No position assumptions beyond the stated section and convexity are required.

**Matching boundary contacts.** Every noncap facet of the child lies on a supporting plane of the joined polytope. Indeed its relative interior away from the cut is on the exterior of the union. The tip p is strictly inside each of these supporting halfspaces. If the plane of such a facet contained p, the convex hull in this plane of p and the facet would cross the cap plane in a segment of positive length. The segment would be in the boundary of F, since the section is F and the plane supports the entire polytope. Its open part would be interior to the planar hull just constructed and lie along a true polytope edge, which is impossible. Thus p sees only F. Adding p to the child adds exactly pF, by the visible-facet decomposition. Coning its noncap facets from p therefore fills exactly the child together with the one old host tetrahedron.

Open the child's facet cycle by deleting F. Triangulate each visited facet in a strip between its two specified sides, using the marked cap sides at the ends. Cone from p. This is a spanning cell path from one prescribed triangular interface to the other, with positive volume throughout. All three old faces p*e on the host interface stay whole. Substituting this path for pF realizes the required host traversal. [Polygon strip proof](../facet-path.md)

**Different cell contacts.** If the child cell at F has tip q, the segment pq crosses the relative interior of F: a crossing on its boundary would place both tips on a plane exposing a true edge or vertex of the union. Flip the two owner cells to three tetrahedra on pq indexed by the sides of F. Open the child cycle by removing its owner. One of the host's two marked sides is shared with the child pair. Starting at the new cell on that side, take the opened child path to the new cell on the other child side, then move to the new cell on the remaining host side. This visits all three new cells and every other child cell exactly once. [Two-cycle splice](family.md)

**Trees of pieces.** Start at any piece carrying a Hamiltonian path and attach the other pieces one at a time. Each intermediate connected union is convex, being the intersection of the full hull with the inward halfspaces at the remaining cuts. Each pending cap remains a whole triangular face. Its edges remain exposed in the current union, so the same argument applies at every step. In particular if a simplicial polytope is cut along separating triangles, it suffices that its root admit a Hamiltonian mesh and that every possible host contact pair at each incoming child cap pass one of the two tests. A tetrahedral child always passes the boundary test.

## Every small four-connected simplicial child

**Finite theorem.** Every four-connected simplicial child with at most 20 vertices can be attached at any triangular facet, accommodating all three possible host pairs, in every convex realization. This includes a third construction on the exceptional marked pairs left by the two tests above.

For this third construction work directly in the convex hull of p and the child. Its boundary is obtained by stacking p on F, as proved above, so the three specified exterior interface triangles are p*e. Choose an old vertex z for trial deletion. All surviving boundary triangles missing z are strict facets of the smaller hull. Project the visible patch from z to its vertex figure before deletion: its triangles cover a convex polygon with the old neighbors of z in their original cyclic order and no new corners. In fact any vertex on a strictly visible facet is a neighbor of z: perturb that facet's functional to uniquely expose the vertex while keeping z strictly higher, and interpolate with a functional exposing the vertex in the original hull until z ties it. Conversely each extreme ray of the tangent cone must occur in the visible patch. This is the [visible patch argument](../degree4/low-degree.md). The retained triangles and a geometric triangulation of the visible facets therefore have combinatorics among the polygon triangulations enumerated by the checker. The retained triangles stay strict because all original facets were strict triangles. Any facet newly created on deletion must be visible: its plane either excludes z on the outer side or would already have been a supporting plane of the original hull, whose simpliciality forbids any additional coplanar vertex there. The finite examples use a vertex outside the rim distinct from z, so the remaining hull is full-dimensional.

For each possible triangulation of that polygon, try an apex outside the rim. Cone the remaining hull from it, using that chosen triangulation on the visible patch, and then place z back over the patch. In the actual realization choose a triangulation compatible with the true exposed facets. The cone cells over its patch triangles have positive volume since the apex is on none of these facets. The returning cells with z are positive by strict visibility. The finite search requires an explicitly checked spanning path between the two specified outer triangles for **each** polygon triangulation, allowing different apex choices in different cases. This exhausts all realizations without any assumption on the signs of nonfacial determinants. [Deletion-and-placing checker](cap-placing.py)

For reproduction, use plantri 5.8 and Python 3.10 or later. The [native checker](cap-census.cpp) enumerates boundary cycles and pulling cycles until every cap pair is covered or the options are exhausted. The [Python implementation](cap-census.py) enumerates both families independently. A pair of sides of a triangle is encoded by their common corner. Each returned cycle is checked for coverage and contacts. The placing code checks endpoint ownership and all consecutive shared faces. For a direct replay through 17, place the plantri binary on PATH and run from the problem directory:

~~~sh
c++ -std=c++20 -O3 gluing/cap-census.cpp -o /tmp/seam-census
for n in 6 7 8 9 10 11 12 13 14 15 16 17; do
  plantri -c4a "$n" | /tmp/seam-census
done > /tmp/seam-report
rg '^residual ' /tmp/seam-report | python3 gluing/cap-placing.py
~~~

There are 1, 1, 2, 4, 10, 25, 87, 313, 1,357, 6,244, 30,926 and 158,428 four-connected types in these orders. At each order 14 through 17 exactly one type has missing pairs after the first two tests; each has two such pairs, all repaired. A separate [angle argument](cap-angles.md) also resolves these eight pairs.

For orders 18 through 20 one can restrict the input to McKay's compulsory-edge catalogue. Every cubic polyhedral graph on at most 36 nodes is Hamiltonian, and the duals in question have 32, 34 or 36 nodes and no triangular face. A prescribed pair is absent from all boundary cycles exactly when the third edge at its node occurs on every cycle. Consequently any type that actually needs a further test appears in the catalogue. Filter out records whose primal has a separating triangle, then apply the same tests. [McKay's definition and data](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html) · [Holton and McKay](https://doi.org/10.1016/0095-8956(88)90075-5)

| Child vertices | Input records | Four-connected primal records | Types requiring placing | Pairs repaired |
|---:|---:|---:|---:|---:|
| 18 | 40,659 | 7,203 | 6 | 20 |
| 19 | 225,731 | 31,181 | 7 | 14 |
| 20 | 1,266,106 | 130,886 | 16 | 50 |

Use the [pinned reader](cap-aedge.py) with the uncompressed files named planarcubic_aedge_32.pc, planarcubic_aedge_34.pc and planarcubic_aedge_36.pc in a data directory. The [download instructions and hashes](../catalogue/order50.md) identify the inputs.

~~~sh
for n in 32 34 36; do
  python3 gluing/cap-aedge.py --ascii DATA_DIRECTORY "$n" | /tmp/seam-census
done > /tmp/seam-large
rg '^residual ' /tmp/seam-large | python3 gluing/cap-placing.py
~~~

In particular, any simplicial polytope whose separating-triangle pieces all have at most 20 vertices admits a Hamiltonian mesh, without a limit on their number. The root has a Hamiltonian mesh by the [size bound](../catalogue/README.md). One larger root is allowed whenever it independently has such a mesh. The finite theorem relies on the enumerator and catalogue completeness; it is outside Lean. Nazeeh Abdul-Hadi specified the unrestricted question and all-mesh counterexample criterion. OpenAI Codex developed the marked attachment constructions and computations.

The same assembly permits arbitrarily many additional children that each have one polygonal facet, no nonfacial true triangle, and at most 11 vertices. Their triangulated boundary cycles supply every required contact pair. [One-polygon marked census](../specialization/catalogue/order27.md)
