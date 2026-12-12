# Two contacts across a quadrilateral section

Let a plane through the interior cut out a section $B$ of a convex 3-polytope have four sides, all true hull edges. Call one side the child $Q$ and assume all vertices strictly on that side have degree at most four. Let $p$ be any vertex strictly on the host side.

**Theorem.** For any two distinct sides $e,f$ of $B$, the region $Q\cup(p*B)$ has a vertex-only tetrahedralization with a Hamiltonian path between the two triangles $p*e,p*f$. All four lateral triangles stay whole. This also works for an arbitrary number of sides if some vertex off $B$ in $Q$ has degree three or is incident only with triangular facets of $Q$.

Consequently an interval of a host traversal filling the pyramid can be replaced with its two exterior contacts intact, including in a cycle. The hypothesis on the interval includes an intact interface along the four lateral triangles. The pyramid need not be retained in the resulting subdivision. There are no general-position assumptions. The [marked-disk theorem](marked-disk.md) proves the geometric reduction to a cone from $p$ on the nonbase disk. It also handles any pair unless the connected graph $H$ off $B$ is a cactus and every off-base vertex has degree four. From now on assume this exceptional case.

## A replacement rule

At an interior vertex $x$ incident with four triangles, temporarily replace its star by one quadrilateral tile. Its four neighbors form the link cycle. Use the two-run boundary coloring with the prescribed changes. If the reduced disk admits a forest extension, apply the disk construction treating the tile as a combinatorial polygon. A single traversal through the tile, with any two distinct sides, lifts by the [four-spoke theorem](../descent/four-spoke.md) in the original cone. Two traversals pair consecutive sides noncrossingly, so use the two corresponding pairs of neighboring cells in the original four-cell ring. This works simultaneously on triangle-disjoint stars, even if the tiles share edges. Triangulate the ordinary faces as prescribed by the disk construction before performing the geometric replacements. The virtual quadrilaterals need no planar realization. All rim contacts and all triangles separating different regions are preserved.

If the removed star uses only original triangles, the remaining interior vertices have degrees at most four. Each nonempty component of $H-x$ contains a neighbor of $x$ whose degree has dropped. Hence no component can be hard. If no interior vertices remain the disk is itself a tile. This proves the last assertion for an arbitrary rim. More generally we may first cut ears on polygonal facets at a chosen vertex to give it four incident triangles. Count the new diagonals as edges when applying the degree test. In the cases below none of these diagonals creates a rim chord.

## The quadrilateral count

A singleton $H$ gives a four-cell ring directly. Suppose first that $H$ is a single cycle. Each vertex spends one different rim edge as in the [interval count](marked-disk.md#counting-rim-intervals). The number of red neighbors on these two-point attachments would have to be constant in a hard pair. A split at every pair needs at least three changes. No split needs at least three unchanged edges. Neither is possible on a quadrilateral. So the original cone works.

If $H$ is a tree, including the single edge, use the disk count. All nonbase facets are triangles. Indeed, writing $n=|V(H)|$, there are $n-1$ interior edges of the disk and $4n-2(n-1)$ edges to the rim, in addition to the four sides. This gives $3n+5$ edges, the triangulated-disk count on $n$ interior and four boundary vertices. The replacement rule applies.

In any remaining case there are at least two end blocks, each spending at least two edges. Hence there are just two, spending all four edges. The block-cut tree is a path. Each end block is an edge or a triangle with one cut vertex. There is no intermediate cycle since it would have a noncut vertex spending another edge. The intermediate blocks are bridges.

At least one end block is triangular. Take an end triangle $xyz$, where $z$ is the cut. The vertices $x,y$ see successive pairs $a,b$ and $b,c$ of rim vertices, respectively, after reversing orientation or exchanging their names as necessary. Indeed the attachments occur consecutively around that end block, and a change between the last attachment of $x$ and the first of $y$ would spend a fifth edge. The faces $xab,ybc,xyb,xyz$ are triangles. For the first two, consecutive edges at the interior vertex lie on a face containing the corresponding rim edge, hence the triangle. For $xyb$ and $xyz$ the bounded sectors are empty by the end block and attachment order. Equivalently the two noncut degree-four vertices have cyclic neighbors $a,b,y,z$ and $b,c,z,x$ up to reversal, with the indicated triangular sectors bounded by true edges.

The one remaining face at $x$ uses $z,x,a$. If it is not triangular, clip its ear $zxa$ by the diagonal $za$. Then suppress the four triangles at $x$ as one tile. Vertex $z$ loses $x$ and gains at most one neighbor, $y$ loses $x$ without compensation, and $H-x$ remains connected. The new diagonal, if any, has an interior endpoint. The extension test and replacement rule finish the proof.

## Why changing the mesh matters

Take the rim $(1,1,0),(-1,1,0),(-1,-1,0),(1,-1,0)$ in order $0,1,2,3$. Add $4=(1,1,1),5=(-1,-1,1)$ and $p=6=(0,0,-2)$. The marked sides $01,12$ isolate corner $1$. In the cone disk both interior vertices see two neighbors of the other color on the rim, so both are forced to the color of $1$. Together with $1$ they would give a monochromatic triangle. Thus no such marked cone works. An unrestricted traversal with these marks is
$$
0136,\quad0134,\quad1345,\quad1235,\quad1236.
$$
The middle three cells fill the upper cap. This example distinguishes a failure at prescribed cone contacts from a failure of the original existence question.
