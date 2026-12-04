# One polygonal facet and up to 26 vertices

**Finite theorem.** Every convex 3-polytope on at most 26 vertices with at most one facet having more than three vertices has a vertex-only tetrahedralization whose face-adjacency dual graph contains a Hamiltonian path. The exceptional facet can have any number of vertices. No general-position assumption is necessary. A larger polytope in this class is covered whenever degree-three removals bring it within the same bound.

Call a face of a cubic polyhedral plane graph good if deleting its boundary vertices leaves a Hamiltonian path. This calculation strengthens the [simplicial certificate bound](../../catalogue/README.md). In every triangle-free non-Hamiltonian graph in the relevant census and for each prospective fan center, it exhibits a good face that equals the center face or shares no edge with it. Census completeness is the external enumeration input. [McKay's data](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html)

## Geometric argument

First remove a degree-three vertex x whenever there are more than four vertices. Write a,b,c for its neighbors. In affine coordinates based at x with unit vectors a−x,b−x,c−x, the tangent cone is the nonnegative octant. The plane through abc is the plane of coordinate sum one. Its intersection with the polytope is precisely abc, since all of abc belongs to the polytope. The part on the x side is xabc. All other vertices have coordinate sum strictly greater than one by extremality. Deletion of x therefore cuts off exactly xabc, leaving the facet abc on the convex hull Q of the remaining vertices. Each old incident facet with k sides becomes a facet with k−1 sides when k≥4, and disappears when k=3. Each old facet missing x survives. The facet bound in the statement is preserved.

To restore x after solving Q, let rabc be the tetrahedron incident to abc. The segment xr crosses abc. A crossing at a vertex of abc would put that vertex strictly between x and r and contradict extremality. An interior crossing gives the usual triangular bipyramid and three tetrahedra around xr. Their dual is a triangle. External faces rac, rbc and rab attach to distinct new cells, so the old path can enter and leave through the prescribed faces while visiting all three.

For a crossing in the relative interior of ab, the plane xab supports the tangent cone and the whole polytope. Both diagonals xr and ab cross in their relative interiors. The four points x,a,r,b form a convex quadrilateral in this supporting plane, and xabc together with rabc forms a pyramid over it with apex c. Use the other diagonal xr to split the pyramid into the tetrahedra with vertex sets {x,a,r,c} and {x,b,r,c}. Their common face is xrc. The old face rab lies on the boundary of the polytope, leaving rac and rbc as the only possible external attachments to the old rabc in the Hamiltonian path. Each transfers to its respective new tetrahedron. A path visiting both in succession can preserve either one or both attachments, including the case of a one-cell old path. The cases of a crossing on bc or ca follow by relabeling. In each replacement all exterior triangular interfaces with other cells are preserved. This restoration argument allows arbitrary facet sizes at a degree-three vertex.

The remaining core is either a tetrahedron or has minimum degree four. In the latter case choose a facet Q as follows. Use the exceptional polygon when present, and otherwise use any triangular facet. Triangulate Q by a fan from one of its corners u. The resulting graph K is a simple spherical triangulation. All old degrees are retained or increased. Its dual G is simple, cubic, 3-connected and has no triangular face. In a cubic polyhedral graph, a nonfacial triangle would require attachments from both sides of its boundary to all three vertices by 3-connectivity, exceeding the available cubic degrees. Thus a triangular-face-free graph here is triangle-free. For m vertices of K the dual has 2m−4 vertices.

A primal vertex p corresponds to a dual face F. If p=u or p lies outside Q, every triangle missing p spans a positive-volume tetrahedron when coned to p. It either belongs to an old triangular facet missing p or is a triangle of Q with p outside its supporting plane. For p=u the fan ensures all triangles in Q contain p. The interior ray from p through each interior point exits in one of the opposite triangles, the cones fill the core and meet face to face. Their face-adjacency graph is G minus the vertices of F. Thus any good p outside Q or equal to u suffices. In particular, all potentially forbidden vertices lie in the open neighborhood of u in K.

**Hamiltonian boundary dual.** A Hamiltonian cycle C divides the sphere into two disks. Each disk is dissected into regions by its chords of G. The adjacency graph of the regions in either disk is a tree, since inserting each noncrossing chord splits one region into two. These trees are the subgraphs induced in K by the two corresponding sets A,B of primal vertices. Every edge across an edge of C connects opposite sides. Each side contains at least one chord. Otherwise all off-cycle edges, a perfect matching by cubicity, would lie in one disk. In a noncrossing perfect matching on a circle, a chord of least cyclic span joins consecutive vertices, since a nonempty shorter interior arc must be perfectly matched by shorter chords. This contradicts simplicity of G. In particular both trees have at least two vertices.

Each leaf of either tree corresponds to a region bounded by a single chord and a contiguous arc of C. Deleting its boundary leaves a path along the complementary arc, so every such leaf is good. Suppose every leaf belongs to the set of corners of Q different from u. Relabel the sides so that u belongs to A. All leaves of its induced tree then neighbor u by the fan. Any branch extending to distance two from u would end at a leaf at distance at least two. Hence A contains only u and its leaves, all in Q. Every v in Q different from u has at least two **original** neighbors outside Q, since its degree before fanning is at least four and only two edges of the polytope at v lie in the polygon. All neighbors outside Q belong to B. Therefore no vertex of B in Q different from u can have degree one in the induced tree B. This contradicts the existence of a B-leaf under the supposition. At least one good apex is available.

**Non-Hamiltonian boundary dual.** Its order is at least 38, and at most 48 when m≤26. The finite calculation exhibits a collection of good faces with empty intersection of their open neighborhoods in K (identifying the faces of G with vertices of K). In particular u is absent from the open neighborhood of at least one good vertex p. Either p=u or p is nonadjacent to u in K. Every corner of Q different from u neighbors u in the fan, so p is usable. Reversing the removals gives the result for the original polytope. [Least non-Hamiltonian order](https://doi.org/10.1016/0095-8956(88)90075-5) · [Catalogue counts, Table 1](https://doi.org/10.1016/j.ejc.2018.09.004)

## Reproduce

**Check the supplied certificates.** Run the following in this directory with Python 3 and curl. The verifier reads the six distributed gzip streams directly and verifies the graph files against [the pinned source hashes](../../catalogue/inputs.sha256). A local directory already containing the graph files can replace `work` in the verifier command.

```sh
mkdir -p work
(cd work && curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/nonham{38,40,42,44,46,48}m4.pc')
python3 check_cover.py work .
```

**Regenerate the witnesses.** For an independent search replay, use the downloaded graph files and a C++17 compiler.

```sh
c++ -O3 -std=c++17 multiface.cpp -o multiface
for n in 38 40 42 44 46 48; do
    ./multiface "work/nonham${n}m4.pc" 3 > "work/three${n}.txt" || exit 1
    ./multiface "work/nonham${n}m4.pc" 3 "work/three${n}.txt" > "work/cover${n}.txt" || exit 1
done
python3 check_distinct.py work work
python3 check_cover.py work work
(cd work && shasum -a 256 -c ../witnesses.sha256)
```

The generator tries distinct facial deletions, searching for a spanning path by extending its current endpoint. It visits several possible starts and faces before increasing the search allowance. Every success produces the full vertex lists of the face and complement path. The independent Python program compares the three sets of face vertices for each record and calls the [single-certificate verifier](../../catalogue/verify.py) on each of the three ordered streams. That verifier checks the pinned source digest, cyclic facial turns, path edges, vertex permutation, and expected graph count. The second pass uses those certificates as seeds. When some fan center is still uncovered, it seeks additional good faces excluding that center from their open neighborhoods. The independent coverage checker walks the original rotations, constructs face adjacency from oppositely oriented darts, verifies each emitted face and path, and checks every possible center against the certified good faces. The C++ search detects shared vertices of faces. In a cubic polyhedral graph two distinct faces meeting at a vertex share an edge. Deterministic digests refer to the uncompressed generated witnesses.

The initial three witnesses covered all fan centers on 19,631 graphs. Each of the other 64,239 graphs required exactly one additional witness in this replay. A witness stream contains one line per face and path, followed by a zero on its own line after each graph's collection. A certificate line gives the graph order, the face size, the face in cyclic order, and the path on its complement, using the catalogue's one-based vertex numbers.

| Dual graph order | Graphs | Covered by first three witnesses | Final witnesses |
| ---: | ---: | ---: | ---: |
| 38 | 6 | 0 | 24 |
| 40 | 37 | 3 | 145 |
| 42 | 277 | 15 | 1,093 |
| 44 | 1,732 | 219 | 6,709 |
| 46 | 11,204 | 2,078 | 42,738 |
| 48 | 70,614 | 17,316 | 265,140 |
| **Total** | **83,870** | **19,631** | **315,849** |

The [order-27 extension](order27.md) also covers the case of one polygonal facet.
