# Arbitrarily many flips before a two-path cover can improve

For every integer $L\ge1$ there is a stacked convex 3-polytope on $3L+4$ vertices with a specified tetrahedralization $T$ of minimum dual path-cover number two. The minimum flip distance from $T$ to **any** tetrahedralization with a Hamiltonian dual path is **exactly $L$**. A shortest route keeps the cover number two through its first $L-1$ moves. The result applies to every general-position realization of the specified stacked type. Moves in either direction are allowed throughout.

**Construction.** Start with a tetrahedron. Stack one chain of $L$ tetrahedra outward on each of three distinct facets. At each subsequent stacking in a chain choose an exposed facet of the preceding new tetrahedron. The stacking tetrahedralization has a central node with three paths of $L$ nodes attached. Its three leaves preclude a Hamiltonian path, and taking two arms through the center and the third arm separately gives a two-path cover. Rational general-position realizations exist: at each step the points just beyond the chosen facet and strictly beneath all others contain an open set, from which finitely many old triple planes can be excluded. In any general-position realization of the resulting combinatorial type, stripping degree-three tips in reverse stacking order recovers precisely the same tetrahedral pieces, by the [degree-three cap lemma](../construction.md).

**Lower bound.** Mark the $L$ internal triangles along each arm, including its attachment to the center. Each has three edges on the final hull: a stacking preserves every old hull edge. The plane of such a triangle cuts the hull exactly in the triangle. Indeed, for each edge a supporting plane exposing just that edge restricts the plane section to the side of the edge containing the third corner. The three resulting halfplanes intersect in the triangle. The original stack describes the two sides, with the outer side consisting of the terminal part of that arm.

Whenever a marked triangle still occurs as a mesh face, the tetrahedra on its outer side have exactly one face adjacency to the other side. Both sides contain cells. A spanning dual path therefore has an endpoint in that outer part: it must use the unique crossing, and cannot cross back. If a marked triangle survives on each arm, the three outer parts have disjoint interiors and require three distinct endpoints. Thus a Hamiltonian triangulation must have lost every marked face on at least one arm.

A two-to-three flip deletes just its common face. The three faces deleted by a three-to-two flip all contain the removed interior edge, while every edge of a marked triangle is on the hull. Consequently each initially present marked face that disappears needs its own forward flip. Any route to a Hamiltonian mesh uses at least $L$ forward flips, even if it includes reverse flips or passes through covers larger than two.

**Matching route.** Regard the center and two arms as a convex prefix; the third arm can be stripped by deleting its tips successively. The prefix already has a spanning dual path. Restore the third arm outward, one cap at a time. In the current prefix let $abcq$ be the cell at the next cap base $abc$ and let $x$ be its tip. The segment $xq$ crosses the base in its relative interior: the section is exactly $abc$, and a boundary hit would put four vertices in a plane. Thus $abcq$ and $abcx$ form a convex bipyramid. Flip them to the three cells around $xq$. They form a dual triangle. The old path's contacts at $abcq$ occur across distinct lateral faces and belong to distinct replacement cells. Traverse all three replacement cells in an order preserving those contacts. This is the one-face [path restoration](../construction.md).

Each operation preserves the outer faces of the local bipyramid, so it can be performed with the whole unprocessed suffix already present. The prefix has a spanning path after every move, and the unprocessed suffix is itself a path. This bounds the cover number by two throughout. The lower bound gives equality before move $L$, and the last move yields a spanning path. In particular, no fixed lookahead depth guarantees a strict improvement from a nonoptimal two-path cover. The existence of a nonincreasing route for arbitrary starting meshes remains open here.

**Independent finite check.** Run `python3 search/check.py` from this directory. The standard-library [checker](search/check.py) verifies the individual stackings of a 13-vertex integer realization and the absence of coplanar quadruples. It enumerates all geometric flips by the two signed sides of each five-point affine circuit. Both circuit triangulations have exactly the same convex support and boundary, so the presence of an entire side permits the replacement. Conversely every general-position two-to-three or three-to-two move occurs this way. It performs a breadth-first search, testing each dual directly by exhaustive simple-path extension.

| Flip distance from the stacking | Distinct meshes at this distance | With a Hamiltonian path |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 9 | 0 |
| 2 | 45 | 0 |
| 3 | 164 | 9 |

The [tree-dual distance formula](tree.md) gives the optimal distance for arbitrary tree shapes and for specified entrance and exit facets. The subdivided claw above also controls the path-cover number at every intermediate move.


For more than one independent dual cycle, a sufficient condition is that no tetrahedron contains two interior edges. The [interior-edge argument](interior-edges.md) reduces this case to [bipyramid assembly](bipyramids.md). An individual bipyramid also admits [prescribed boundary contacts](prescribed-bipyramid.md), with an exact octahedral exception.
