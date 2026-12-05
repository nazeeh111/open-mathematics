# What survives deletion of a stacked vertex?

Let P be obtained by stacking x on a triangular facet F=ABC of a three-dimensional hull Q, with x beneath all its other facet planes. Assume the three sides of F are exposed edges in P. Given a vertex-only mesh T of P, retain **all** tetrahedra missing x. Write k for the number of interior mesh edges at x. There are two different extension questions. Can the retained tetrahedra be completed to any mesh of Q? If T has a Hamiltonian path, can they be completed to a Hamiltonian mesh of Q?

* For geometric completion, k at most two always suffices. At k=3 there is a necessary and sufficient three-diagonal test in the only unpeeled case, and a [seven-vertex example](schoenhardt-deletion.md) fails it.
* For Hamiltonian completion, k at most one always suffices. A [nine-vertex regular Hamiltonian mesh](hamiltonian-deletion.md) fails at k=2, even with a convex cavity. A two-interval condition gives a positive result in this case.

Thus a degree-three vertex of the hull can be easy to add to some Hamiltonian mesh while being impossible to delete from a specified one under the stated retention condition. The original polytope is allowed to choose its mesh freely in the unrestricted problem. [Forward stacking theorem](../construction.md)

## Geometric completion

Every neighbor of x other than A,B,C lies strictly across the plane of F. The cones at x cut F in a triangulation of the triangle with k interior points, one for each interior spoke. The rest of T lies in Q. Each peel of a degree-three point in the [section lemma](section-peeling.md) removes three cells about x, introduces one cell missing x and preserves all previously retained cells. When the section has been restored, delete the single cap xABC. This gives the geometric conclusion for every recursively subdivided slice and hence for k at most two. For nontriangular vertex figures there is a separate [regular-link criterion](projected-link.md).

At k=3 only the octahedral disk can resist this peeling. The remaining cavity is bounded by F and the seven link triangles opposite x. Indeed the portion of the x-star across F consists of radial intervals from F to that link; the link projects bijectively onto F. Only the three corners lie on the plane of F, and every link triangle contains an off-plane vertex, so the interval has positive length over the relative interior. Its boundary sphere has the octahedral incidence on A,B,C and the three far vertices. All six are extreme in P. No additional vertex can occur in a filling of this cavity: a point of the cavity is in the convex hull of its boundary vertices and any other vertex of P is extreme.

There are three opposite pairs of vertices in this boundary. For each pair u,v put its four other vertices in belt order around the abstract octahedron, say w₀,…,w₃. Test the four determinants
$$
  \det(v-u,w_i-u,w_{i+1}-u),\qquad i\pmod 4.
$$
A filling exists **if and only if one of the three pairs has all four determinants strictly of one sign**. The positive witness consists of the four tetrahedra on uv and consecutive belt vertices. To see sufficiency, project transverse to uv. The successive ray angles all turn the same way by strictly less than a half-turn and return to their first direction. Their winding is exactly one. Thus the interiors of the four sectors are disjoint, neighboring tetrahedra agree on their common faces, and the union is a ball with exactly the cavity boundary. It fills the bounded side of that embedded sphere. Necessity of the sign test for this particular fan follows by the same projection.

It remains to justify testing only fans, since any competing filling is allowed. If a cavity filling uses h interior edges, they are among the three opposite pairs. The number of cells is 3+h by Euler and face incidence. Every cell contains at least one of the opposite pairs, and a cell containing two is determined by the choice of these two pairs. Thus the sum of degrees of the interior edges is at most $3+h+\binom{h}{2}$, and each degree is at least three. When h=2 or h=3 equality is forced and every interior edge has degree three. The strict reverse flip proved in the section lemma uses just its three incident tetrahedra. It preserves the cavity and reduces h by one. With h=1 all four cells contain the same pair, so they are exactly its fan. The [Lean census](../lean/OctahedralCavity.lean) refines the count: the incidence equations permit three labeled fans, six two-axis fillings and no three-axis filling. Strict feasibility of a candidate still depends on its coordinates.

## Hamiltonian completion

At k=0 the cap is a leaf and removing it preserves the remaining spanning path. At k=1 the x-star has three cells on xy and the three sides of ABC. They induce a triangle, with at most three external contacts, one per cell. A spanning path can have at most one internal visit to this group, since two internal visits use four distinct contacts. Keep its internal visit if present and otherwise one terminal visit. Other visits only trim a path endpoint. Contract the retained visit to the single cavity cell ABCy, whose ports are the same three outer faces. The resulting path visits every cell of Q exactly once.

At k=2 name the retained cavity pair ABcy,AByv so F=ABc. This labeling comes from undoing the last insertion in the two-interior-point slice and permuting the three corners. The first cell has F on the boundary; the other five cavity facets give the following ports in order:
$$
 Acy,\quad Bcy,\quad ABv,\quad Ayv,\quad Byv .
$$
If the cavity is convex and these five vertices are in general position, its two possible fillings are the pair just given and the three-cell fan on cv. This is the ordinary five-point circuit. Suppose a supplied Hamiltonian path on P uses the x-free cells in at most two contiguous intervals. Then a filling of Q preserving all the x-free cells has a Hamiltonian path.

For the finite routing argument, divide the path outside the x-star into its maximal intervals. Represent each by its one or two attachment ports. A port is used at most once since each interface has just one dual edge. Model a one-port interval by one terminal vertex and a two-port interval by two joined vertices, one at each port. The supplied order induces a spanning path in this model with the original five-cell star. A spanning path in the model after filling suffices: replace each two-port pair traversed together by its original interval in the proper direction. If its two representatives occur separately, they are both global endpoints; split the interval between them. For a single-cell interval in this last case trim one duplicate terminal visit. A single-port interval attaches by its original end. The all-outside-empty case uses a path of the cavity alone.

The [exhaustive table](deletion-ports.py) examines all 142 disjoint singleton and pair patterns, permitting unused ports. The five old cells are the cones from x over the five ports. Precisely four patterns have a path in that model and fail in both fillings. Numbering the ports from zero, they are
$$
  0\mid24\mid3,\qquad 03\mid2\mid4,\qquad
  1\mid23\mid4,\qquad 14\mid2\mid3.
$$
Every one uses three exterior intervals. For a Hamiltonian cycle all outside intervals use two ports. All twenty roof-cycle patterns give a path already in the two-cell filling, so this conclusion also holds for a nonconvex cavity. The two paired patterns 03|24 and 14|23 can lose the cycle in both fillings. The nine-vertex example realizes the first pattern with exactly the specified outside adjacencies and no alternative cavity filling. This proves sharpness of the two-interval guarantee. [Lean port table](../lean/DeletionPorts.lean)

Nazeeh Abdul-Hadi specified the unrestricted objective and the requirement to consider every allowed mesh in an exclusion. OpenAI Codex derived the two deletion thresholds, constructed the fixtures and checked the finite cases. The geometric criterion concerns all completions of a fixed partial mesh. It does not exclude Hamiltonian tetrahedralizations of P or Q with different cells.
