# Convex pieces at articulation tetrahedra

**Theorem.** Let $P$ be a convex three-dimensional polytope with a vertex-only tetrahedralization whose face-adjacency dual $G$ is bridgeless. Let $X$ be an articulation vertex of $G$, identified with its tetrahedron. Deleting $X$ gives exactly two components. Adjoin $X$ separately to each component. Each resulting union of tetrahedra is a convex three-dimensional subpolytope. The two subpolytopes overlap in exactly $X$. On each subpolytope the two faces of $X$ adjoining the other component are distinct true triangular facets, even if $P$ has polygonal facets. This holds at arbitrary cycle rank.

A *block* of a connected bridgeless graph here means a maximal two-connected subgraph. The union of the tetrahedra of every block of $G$, with all its articulation tetrahedra retained, is likewise convex. Its exposed faces toward the neighboring blocks are true triangular facets.

## The two interfaces

Each component of $G-X$ needs at least two face adjacencies to $X$, because a single adjacency would be a bridge of $G$. A tetrahedron has only four faces. Thus there are precisely two components, each using two faces. The pair on either side meet in an interior mesh edge. To see this, every nonbridge adjacency lies on the circular fan of an interior edge by the [link-circle basis](three-edges.md#link-cycles-in-the-core). Such a circle through a face of $X$ must leave $X$ through the other face going to that same component: removing $X$ from the circle leaves a connected path. The intersection of those two faces is therefore the interior edge in question.

Label $X=pqxy$ so that the two faces adjoining the first component $A$ are $pqx,pqy$ and the two adjoining the second component $D$ are $pxy,qxy$. Write $B$ for the union of $X$ with $D$. The circular fan around the open segment $pq$ consists entirely of $X$ and cells of $A$: its two neighbors of $X$ are on the $A$ side, and its remaining cells form a connected path without $X$. Hence $X$ is the only cell of $B$ containing $pq$. Similarly, $xy$ is an interior edge on the other side.

## A geometric description by two halfspaces

Fix $w$ in the relative interior of $pq$. It is interior to $P$. Let $W$ be the intersection of the two closed halfspaces at the planes of $pqx,pqy$ containing $X$. Near $w$ the region $B$ is exactly $W$: its only cell there is $X$, and the two other faces of the nondegenerate tetrahedron $X$ do not contain $w$. The transverse angle of this wedge is strictly between zero and $\pi$.

In fact $B=P\cap W$. Consider a ray from $w$ in a generic direction, avoiding the planes of the two interfaces and the edges and vertices of the triangulation at positive distance before it exits $P$. In the interior of $P$ the ray encounters only transverse crossings of triangle interiors. Membership in $B$ can change only by crossing $pqx$ or $pqy$, the only interior triangles separating its cells from the rest. Each of their planes contains the ray origin, so no such crossing occurs. Throughout its segment in $P$, the ray therefore has the same membership as it has close to $w$. This proves the equality on generic rays. The exceptional directions have empty interior on the direction sphere. Both $B$ (a finite union of nondegenerate closed tetrahedra) and $P\cap W$ (a full-dimensional convex polytope) are closures of their interiors. Equality follows everywhere, including along coplanar boundary edges and vertices.

The plane of $pqx$ now supports $B$. Its intersection with $B$ contains the triangle $pqx$. If it were larger, positive area outside that triangle would have to be covered by other boundary triangles of $B$ in the same plane. The other interface $pqy$ is not coplanar. All remaining boundary triangles of $B$ lie on supporting planes of $P$, whereas the plane under consideration contains the interior point $w$ of $P$. Thus $pqx$ is the entire exposed face, and the same argument holds for $pqy$. Additional mesh vertices on or within this triangle are impossible by extremality of every mesh vertex. The proof with $xy$ in place of $pq$ gives the assertion for the other subpolytope.

Across the cut, the union of the cells of $A$ meets $B$ in precisely $pqx\cup pqy$. Indeed, at any point incident to tetrahedra from both sides, the tetrahedra containing the point are connected by face adjacencies through the point, using its link in the triangulated convex polytope. Such a chain crosses one of the two interfaces. In particular, remeshing $B$ while retaining those two triangles stays face-to-face with all the cells of $A$.

## All blocks at once

The block-cut tree of $G$ has two block neighbors at each articulation vertex, by the two-component result. Fix a block $H$. At every articulation $X$ in $H$ take the closed subpolytope on the side of $H$, including $X$, just constructed. Their intersection (all of $P$ if there is no cut) is convex. It contains the tetrahedra of $H$. Every tetrahedron outside $H$ is separated from $H$ by the first articulation on its route in the block-cut tree; that subpolytope omits its interior. The intersection and the union of the tetrahedra of $H$ therefore agree on all open tetrahedron interiors. Both are closures of their interiors, so they coincide. Each newly exposed triangular facet remains strict: the triangle is retained on its articulation tetrahedron and its supporting plane met the corresponding larger piece in precisely that triangle. Thus the decomposition applies to arbitrarily large trees of blocks.

## Joining a cyclic side to an anchored path

Suppose the old dual on $A\cup\{X\}$ has a spanning cycle. The only two adjacencies of $X$ within that side are across $pqx,pqy$, so removing $X$ from the cycle leaves a spanning path on $A$ whose endpoints are the neighbors across these triangles. If $B$ admits a vertex tetrahedralization with a spanning dual path starting at $pqx$, join that start to the endpoint on $A$ across $pqx$. The union is a tetrahedralization of $P$ by the strict-interface result; the path covers exactly all its cells. One may instead mark $pqy$. More generally, a spanning old-cell path on $A\cup\{X\}$ ending at $X$ suffices when the facet by its last edge can be used as the prescribed start in $B$. These implications do not require a bound on either rank.

In particular suppose one side is formed by two link circles sharing one edge and its endpoints, and the other side has rank three. The symmetric difference of the two circles is a single cycle through every cell of the first side, including $X$: deleting the common edge from both circles gives two internally disjoint paths with the same ends. The other side, with $X$ retained, is convex, bridgeless and has three interior edges by its cycle rank and the ball count. The [polygonal rank-three anchored-path theorem](multicap.md) applies to its true triangular interface. The join therefore gives a Hamiltonian vertex tetrahedralization in every realization of this pattern.

In the [rank-five kernel enumeration](rank5-cell.py), number the necessary axis circles starting at zero in their emitted order. The following are the overlap patterns of the four marked cases. Each pair of circles within the rank-two side shares one edge. On the rank-three side all three pairs share an edge. The last column gives the only pair meeting across the two sides; their intersection is just one cell.

| Failure records | Rank-two circle indices | Rank-three circle indices | Single-cell intersection |
| --- | --- | --- | --- |
| 10, 11 | 0, 1 | 2, 3, 4 | 1 and 4 |
| 28, 29 | 1, 2 | 0, 3, 4 | 0 and 2 |

These incidences follow by intersecting the edge and vertex masks in the [concrete circle families](rank5-cell-glue.py). The circles cover the dual, so the single common cell separates the two sides. Expanding a run only subdivides a link that belongs to one circle; none of the shared links is expanded. The argument covers every run length, every admissible vertex labeling and arbitrary coplanarity on the hull.

Nazeeh Abdul-Hadi selected the unrestricted question and required an all-mesh standard for counterexamples. OpenAI Codex developed the ray proof of convexity, the anchored join and this application. These geometric arguments are outside Lean.
