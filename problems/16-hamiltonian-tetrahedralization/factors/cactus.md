# A vertex-only mesh with cactus dual

Let a simplicial convex 3-polytope have a tetrahedralization using only its vertices whose dual is a **cactus**: any two distinct simple cycles have at most one vertex in common. Then the facet-adjacency graph of the polytope has a Hamiltonian cycle. Moreover, for any one prescribed facet and any two of its three sides, a boundary-dual cycle can be chosen to use those two contacts at that facet. In particular every convex realization of this simplicial boundary type admits a vertex-only tetrahedralization with a Hamiltonian path in its triangular-face adjacency dual. The [four-port calculation](tree-ports.py) proves the boundary traversal, and the [facet-deletion theorem](../facet-path.md) converts it to a geometric tetrahedralization. We first identify the boundary assembly for a bridgeless cactus, then join the general case along its bridges.

## The cycles and the labels

Let the mesh have $n$ vertices, $i$ interior edges, $t$ tetrahedra and $f$ interior triangles. A triangulated boundary sphere has $3n-6$ edges and $2n-4$ triangles, since all vertices are on the boundary. Counting tetrahedron faces and applying Euler's formula for the ball yield

$$
 t=n-3+i,\qquad f-t+1=i.
$$

The connected dual has binary cycle rank $f-t+1$. In a cactus this equals its number $b$ of simple cycles, since each cycle is a block and deleting one edge per cycle leaves a tree. The tetrahedra incident to an interior mesh edge occur in circular order around it, giving a simple dual cycle. Different interior edges give distinct cycles: if two such cycles were equal, at a shared tetrahedron the same two triangular faces would contain both edges. The intersection of those two faces is a single edge. Thus all $b=i$ cycles are precisely the interior-edge stars. This counting argument also applies when bridges are present. [Interior-edge and dual-rank counts](../descent/interior-edges.md)

In the nontrivial bridgeless case each tetrahedron belongs to one or two cycles. Indeed each incident cycle uses two faces and the dual degree is at most four. When two cycles meet, their respective interior edges in the shared tetrahedron are opposite. Adjacent mesh edges would lie together in a triangle used by both link cycles, contradicting the cactus assumption. The usual tree of blocks and cut vertices is therefore just a tree of cycles with one tetrahedron shared at each join. A leaf cycle may have any length at least three.

Root this tree at a cycle about mesh edge $pq$. With rim vertices $r_1,\ldots,r_m$ its cells are $pqr_jr_{j+1}$ (cyclic indices), and the rim labels are distinct because the edge link is a simplicial circle. At one of its tetrahedra write $x=r_j,y=r_{j+1}$. If there is a child cycle there, it is about the opposite edge $xy$. In its rim, $p,q$ are consecutive because its parent cell is $xypq$. Its remaining cells run along the other rim arc

$$
  p=z_0,z_1,\ldots,z_{\ell-2},z_{\ell-1}=q,
  \qquad xyz_s z_{s+1}\quad(0\le s<\ell-1)
$$

where $\ell$ is the child cycle length.

There is no hidden identification of vertices from different branches. To see this, construct the abstract list above using fresh formal labels for the $\ell-2$ new rim vertices at each child cycle. The root has $m+2$ labels on $m$ cells. Each child adds $\ell-2$ labels and $\ell-1$ cells. With $b$ cycles this makes $t+3-b$ formal labels. Mapping these labels to the vertices in the actual link cycles surjects onto every vertex, since the cycles cover the tetrahedra. The number of actual labels is $n=t+3-i=t+3-b$. The mapping is therefore bijective. All simplices are the subsets of the listed tetrahedra, so this comparison checks all face incidences as well. In particular this description uses no assumption that a partial union of geometric stars is convex.

## Boundary patches

Initially the free sides at $pqxy$ form a patch of two triangles $pxy,qxy$. Its four boundary edges are $px,py,qx,qy$. A child at $xy$ replaces these two triangles by a chain of $\ell-1$ pairs

$$
 (xz_s z_{s+1},\;yz_s z_{s+1}),\qquad 0\le s<\ell-1 .
$$

These are the free sides of the new tetrahedra. Each consecutive pair of patches has exactly two connecting boundary-dual edges, on the shared primal sides $xz_s$ and $yz_s$. At the ends the same four edges $px,py,qx,qy$ attach to the outside. Thus when the parent's ports are labeled by row $p,q$ and column $x,y$, the new row labels within each child patch are $x,y$ and its columns are $z_s,z_{s+1}$. The swap of row and column happens once for the whole replacement. A descendant can replace either pair in exactly the same manner. The root closes cyclically with $m$ patches connected in order at the two rows $p,q$.

For a direct incidence check, before adding descendants the portion of a child's star outside the parent cell is the join of edge $xy$ with the path $z_0,\ldots,z_{\ell-1}$. Its intersection with the old complex consists of the triangles $xyp,xyq$ and their subfaces, since every other rim vertex is fresh and $pq$ is not an edge of the nontrivial path. Thus the two replaced triangles were on the intermediate abstract boundary, and all new sides and exterior connections are precisely those just listed. This also proves the recursion by growing the cycle tree from its root. The terminal two-triangle patches have two incident port edges at each triangle, an option retained in the traversal calculation. Only the final actual boundary is used for the Hamiltonian cone, where simpliciality makes each triangle a true facet.

## Bridge cuts

A bridge gives a triangular full section of the convex polytope. All three of its sides are boundary edges, because an interior side would put the bridge on the link cycle of that side. Each side is a true polytope edge by simpliciality. Supporting planes at the three sides intersect the section plane in the three halfplanes defining the triangle. Cutting along every such section gives convex simplicial pieces, with a tree of interfaces. Each resulting mesh has bridgeless cactus dual or consists of one tetrahedron. The preceding construction therefore gives a Hamiltonian boundary-dual cycle on every individual piece. [Bridge-section proof](../obstruction/bridges.md)

The marked-contact calculation for the bridgeless piece permits any two contact edges at any prescribed facet. Indeed the tetrahedron containing that boundary face lies on only one cycle, since a shared tetrahedron uses all four faces for internal adjacency. Root at its cycle. The marked face belongs to an elementary two-triangle patch in the root ring. Prescribing its two contacts is precisely one of the three marked tests on that elementary patch. A one-cell piece also permits every pair, as its boundary dual is the complete graph on four vertices. [Marked four-port calculation](tree-ports.py)

To obtain the global assertion with a prescribed facet, root the chamber tree at the piece containing that facet. Choose a cycle there with the required contacts. Process chambers parent before child. A cap triangle of the current assembly has a node on its boundary-dual cycle, where the two used links pick out two distinct cap edges. Use the marked-contact property to choose a cycle on the incoming piece using exactly the same two sides at its cap node. Delete the cap node from both cycles. The two spanning paths reconnect across those two matching sides into one cycle, because the two triangles just across each side become neighbors on the glued sphere. Triangles on either side of a cap lie on opposite sides of its section plane, so the reconnected parts are disjoint. The triangles that remain on the boundary retain their cyclic adjacencies apart from substituting the neighbor on the far side of a used cap edge. Thus the designated contacts at the root facet still use the prescribed sides even when it is adjacent to the cap. All later caps remain available as boundary nodes. In the end every true boundary triangle of the original polytope appears once, and coning after facial deletion proves the desired Hamiltonian-path existence. The resulting boundary-dual cycle is determined by incidence, so it applies to every convex realization of that boundary type.

## A necessary vertex degree for this mesh class

Every simplicial hull admitting such a mesh has a vertex of degree at most four. For a piece with a single link cycle, it is a bipyramid whose rim vertices have degree four, and any boundary triangle leaves a vertex of degree at most four outside it. For rim length three one can also use the other pole, whose degree is three. A bridgeless piece with two or more link cycles has two leaf cycles. A leaf cycle has a rim vertex outside the four labels of its attachment cell. By the fresh-label count, this vertex occurs only in the private cells of that leaf. Its neighbors in the boundary are exactly the two poles and its two neighboring rim vertices. Vertices obtained from different leaves this way never occur in a common tetrahedron and therefore are nonadjacent. A triangular cap can contain at most one of them.

In the presence of bridges, take an end piece of the triangular-section tree. In a tetrahedral end piece the vertex off its cap has degree three. In a cyclic end piece use the preceding argument to find a low-degree vertex off its sole cap. All other pieces are beyond that cap, so every neighbor of the chosen vertex belongs to the end piece. In particular a simplicial polytope with minimum degree five, such as an icosahedron, has **no** vertex tetrahedralization with cactus dual. This restricts the reach of the criterion.

Nazeeh Abdul-Hadi selected the unrestricted existence question and the all-tetrahedralizations requirement. OpenAI Codex developed the cactus decomposition and its verification. The unrestricted question remains open. [Open Problems Project](https://topp.openproblem.net/p29)

## A geometric test on individual triangles

The cactus hypothesis is equivalent to **no triangular mesh face containing two interior mesh edges**. In a cactus, two such edges would have distinct link cycles sharing the dual adjacency across that face. Conversely under the stated face condition the $i$ interior-edge link cycles have disjoint edge sets. They are independent and hence a basis of the dual cycle space by its dimension $i$. A simple dual cycle must be one basis member: the union of two or more edge-disjoint cycles is either disconnected or has a vertex of degree at least four. Two of these basis cycles cannot share two distinct nodes, since that would also produce a simple cycle using parts of both. Thus the dual is a cactus. This allows two opposite interior edges in one tetrahedron and settles the gap identified in the [earlier result for disjoint edge stars](../descent/interior-edges.md).

Every degree-three **or degree-four** vertex $v$ of the simplicial polytope can serve as the common apex of a Hamiltonian mesh in this class. Its incident true facets give a triangle or quadrilateral in the cubic boundary dual. At one node on this facial cycle prescribe the two sides that continue along the cycle. The boundary Hamiltonian cycle obtained above now visits three consecutive incident facets. In the degree-four case, the fourth facet has only one neighbor across a side outside this quadrilateral, so it uses at least one of its two quadrilateral adjacencies on the tour. This extends the three-facet interval to four; the full four-cycle alone cannot be the tour because further facets exist. In either case deleting that interval leaves a spanning facet path for coning from $v$.

Run `python3 cactus_fixture.py` here for an integer-coordinate example with edge-link cycles of lengths five, four, three and five and one bridge. The given 15-cell mesh has three terminal cyclic branches and no Hamiltonian path. The four-port construction produces a boundary cycle, which gives a different, geometrically checked 18-cell Hamiltonian mesh on the very same 14 vertices.
