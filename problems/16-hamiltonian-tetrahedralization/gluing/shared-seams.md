# A 76-vertex polytope on which every pulling apex fails

There is a simplicial 3-polytope with 76 vertices such that every pulling tetrahedralization needs at least two vertex-disjoint paths to cover its cell dual. Every convex realization of this combinatorial type also admits a vertex-only tetrahedralization with a Hamiltonian dual cycle.

More generally, for every integer $t\ge4$ there is such a type on $18t+\lceil t/2\rceil+2$ vertices for which every pulling dual needs at least $\lceil(t-1)/2\rceil$ paths. At an apex belonging to the seed polytope the stronger bound is $\lceil t/2\rceil$.

## Construction

Use the 21-vertex simplicial polytope whose boundary dual is the certified 38-vertex non-Hamiltonian cubic polyhedral graph $H$. Delete its marked triangular facet, dual to node $s$. The remaining disk has 37 triangles, 18 vertices off its boundary, and triangle dual $H-s$. Its three boundary sides have distinct owners, precisely the former neighbors of $s$. When this disk is capped again, two certified pulling cycles use different pairs of side labels at the cap. The graph, non-Hamiltonicity check and the two cap cycles are reproducible from the [fragment certificate](../hard-instance/README.md) and the [attachment-cycle checker](family.py).

Start with the boundary of a tetrahedron for $t=4$. In general, take a stacked simplicial seed on $b=\lceil t/2\rceil+2$ vertices, which has $2b-4\ge t$ triangular facets. In each of $t$ distinct original facets, replace that face by a copy of the disk, retaining its three original sides. Choose all vertices off the boundary of each copy fresh. Replacing disks one face at a time gives a triangulated sphere even when the faces share edges. Its graph is simple and maximal planar, hence 3-connected. Steinitz's theorem and uniqueness of the planar embedding give the stated convex simplicial type. The vertex count is $b+18t$, giving $4+4\cdot18=76$ for the tetrahedron.

## Why sharing boundary vertices still forces path endpoints

Pulling at a vertex $p$ gives one tetrahedron for each boundary triangle missing $p$, and their dual adjacencies are exactly the shared sides of the surviving triangles. In a path cover count one slot at each path end and two for a singleton. The copies have disjoint triangle sets, even when their boundaries share an edge.

If $p$ does not belong to a copy, the entire fragment $H-s$ survives. Suppose no endpoint slot lies in it. Every one of its vertices then has degree two in the path cover. The number of used exits is even, positive, and at most three: zero exits would give a cycle in a union of paths. Exactly two exits are used. The cover inside the fragment has just one path, because any other component would be a cycle. Its ends are distinct neighbors of $s$, so this path closes through $s$ to give a Hamiltonian cycle of $H$, a contradiction.

If $p$ belongs to the boundary of a copy, at most the side opposite $p$ can give an exit. Its owner is a surviving triangle: a triangle owning that side and containing $p$ would be the deleted cap. Thus the surviving fragment is nonempty. An endpoint-free restriction would again have to use a positive even number of exits, which is impossible with at most one. This argument also covers a disconnected surviving fragment.

For a seed apex every copy satisfies one of these two cases. For a private apex only its own copy can fail the tests. Counting distinct endpoint slots across the copies proves the two bounds.

## Hamiltonian tetrahedralization in every realization

Every seam triangle is a full plane section. Each of its sides is a true polytope edge, with an exposing plane restricting to the line of that side in the triangle plane. The three restrictions confine the section to the triangle. Since the seam is nonfacial, there is material on both sides. Its boundary separates the private disk from the rest of the boundary sphere. In particular all nonshared vertices of the other disks lie on the other side. Cutting off one disk and capping the cut therefore leaves the other seam triangles available intact, including seams with a common edge. The remaining pieces are convex hulls of their original vertices; there are no new edge intersections other than seam vertices. Repetition recovers the convex seed and all the capped fragments. [Triangular section proof](../hard-instance/README.md#why-the-four-geometric-seams-are-triangles)

A stacked seed on at least five vertices admits a Hamiltonian cell cycle in every realization. Its first two stacked tetrahedra form a triangular bipyramid. Flip to the three tetrahedra around the tip-to-tip segment to get a cycle. Every additional stacked tetrahedron attaches across a triangular section of exposed edges. Flip it with the host cell on that section, and replace that host occurrence by a path through the resulting three mutually adjacent cells, preserving its two old cycle contacts. Attach each capped fragment using its two distinct cap pairs and the [cycle-splicing theorem](family.md). Each splice preserves the other seam triangles.

For a seed consisting of just the tetrahedron, begin with a certified cycle in one capped fragment. Attach the central tetrahedron across the fragment's cap by the same strict flip and three-cell substitution. This gives a cycle to which the remaining three fragments can be attached. In both constructions strictness follows from the exposed seam edges: the segment joining the two opposite tips crosses the triangular section, and a crossing on its perimeter would force the two tips onto the same exposed edge. The resulting mesh uses only the original vertices.

Escalona, Fabila-Monroy and Urrutia used protected non-Hamiltonian fragments in their published 84-point obstruction. Earlier work also treats failure of a single pulling apex as a universal strategy. The count here comes from attaching the fragments directly to the seed and accounting for apices on shared seams. The minimum size of an all-pulling obstruction is not determined here, and the argument makes no priority claim. [Escalona, Fabila-Monroy and Urrutia, §4.1](https://arxiv.org/pdf/1210.5484) · [Chin, Ding and Wang](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf)

Nazeeh Abdul-Hadi selected the unrestricted vertex-only question and required any counterexample to exclude all tetrahedralizations. OpenAI Codex derived the shared-seam endpoint count and the Hamiltonian assembly. These conclusions are outside the Lean verification.

Run `python3 gluing/shared-seams.py` for the tetrahedral seed. The [checker](shared-seams.py) constructs a 141-cell Hamiltonian cycle. At private vertex 4, the 143-cell pulling dual admits a cover by two paths, with 69 and 74 cells, attaining the lower bound. Pass `--json OUTPUT` for the full boundary and orders.

For a stacked seed in this construction, the [exact distance from the nearest pulling cone](shared-seam-distance.md) is t−3 ordinary flips in every realization; at t=4 one strict forward flip suffices. The analogous distance to a spanning cycle is t−1, and the minimum pulling path-cover number is exactly ⌈(t−1)/2⌉.
