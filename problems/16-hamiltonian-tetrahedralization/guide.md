# Walking through a convex polytope

[The question](https://topp.openproblem.net/p29) · [What remains](#what-would-settle-the-problem) · [Proofs and examples](#which-paper-should-i-read) · [Verification](#what-has-been-checked) · [All project results](README.md)

**Can we cut every convex three-dimensional polytope into tetrahedra and walk through them all exactly once?** At each step we must cross an entire triangular face. We can use only vertices already on the polytope. We choose both the cuts and the walk.

The general question is **open**. It has a positive answer for [simple polytopes](simple/), [vertices on two planes](two-plane-join.md), [maximum degree four](noncofacial.pdf) and [at most 21 vertices](four-cycle-cuts.pdf). The last two results include polygonal facets and coplanarities. The size bound uses a computer-assisted proof.

## Why the first and last faces matter

A tetrahedron is a **cell**. Draw one dot for each cell and join two dots when their cells share a whole triangular face. This is the **dual graph**. The walk we seek is a Hamiltonian path in that graph. Cells must have positive volume, fill the original polytope and intersect only in common faces, including edges and vertices.

Suppose we want to replace part of a walk. It must still enter through the old entrance triangle and leave through the old exit triangle. Call those two faces the **contacts**. Here is the smallest example we need. A string of letters names the convex hull of those vertices.

![Two tetrahedra with both contacts at the same cell. Drawing an interior edge instead gives three tetrahedra, with a path through all three between the original contacts.](figures/exchange.png)

*On the left* the walk enters through $pac$ and leaves through $pbc$. Both belong to $pabc$. To visit $pabd$ as well, we would have to visit $pabc$ twice.

*On the right* the edge $cd$ replaces the internal triangle $pab$. Follow the arrows. The walk now visits $pacd$, then $abcd$, then $pbcd$. The shared triangles are $acd$ and $bcd$. The two contacts, all five vertices and the entire outside surface stay fixed.

You can check this with $p=(0,2,0)$, $a=(-2,-1,0)$, $b=(2,-1,0)$, $c=(0,0,2)$ and $d=(0,0,-2)$. The midpoint of $cd$ is the centroid of $pab$. Cutting that triangle at the crossing and joining its three parts to $c$ and $d$ gives a common subdivision of the two pictures. The crossing is only a proof device. Neither mesh includes it as a vertex.

This change is called a **flip**. The segment must actually pierce the triangle. When the four base vertices lie on one polygonal facet instead, changing its diagonal can give a two-cell version. The putative middle cell would have zero volume. See [Lemma 6.1 and Figure 4](blocked-triangles.pdf#page=15).

### How the example scales up

Cut a polytope along a triangle whose three sides are edges of the polytope. Suppose one half already has a walk. Find the tetrahedron next to the cut. Record the faces used to reach that cell and to leave it. A walk through the new half **together with this one tetrahedron**, using these same contacts at its ends, can replace the visit in the old walk.

[The eight-vertex example](gluing/seam.md) shows why merely joining two given walks at a cut can fail. [The gluing proof](four-cycle-cuts.pdf) specifies when the replacement is legal. If there are several crossings, record which ends connect to one another too. A wrong pairing can close a cycle while part of the polytope is still unvisited.

## What changes at an octagon

One construction begins with triangles on the surface. Pick a vertex $p$ and look at its neighbors in cyclic order. Removing the triangles at $p$ leaves a disk. Its **rim** is the cycle of those neighbors. Degrees in this discussion count edges of the chosen triangulated surface, including facet diagonals.

![On a nonagon the paths pair sides zero and one, two and three, and five and six. Two octagons have six odd neighbors each, consecutive in one and divided into two groups in the other.](figures/rims.png)

**Left.** If the disk has nine sides and every vertex has even degree in the disk, its triangles can be covered by three paths. Each path joins consecutive sides. Every three consecutive sides contain at least one contact. The drawing shows the pairs in a [46-vertex example](nine/). The arcs record just the ends. The checker recovers the paths.

**Middle and right.** Solid dots are neighbors of odd degree on the sphere. Suppose every vertex outside this neighborhood and $p$ has even degree. Color adjacent disk triangles black and white. Count the rim sides of each color, calling the smaller count $t$ and the larger $s$. Adding a triangle along each side of the less frequent color gives $s+2t$ sides. Six consecutive odd neighbors give **nine** sides. The two groups of three in the picture give **twelve**. The [nonagon theorem](nonagon.pdf) handles the first outcome. The second falls outside that argument. For the resulting surface cycle to give a tetrahedralization, Theorem 1.4 also imposes a condition on the triangulated facets. It holds automatically when every facet is triangular.

## Which paper should I read?

### What has to change to get a walk?

**[Visibility and Hamiltonian paths through tetrahedra](visibility.pdf)** · 19 pages · 6 figures

**When can we repair a walk one visit at a time?** Assign each missed cell to one visited neighbor. Refill each group on its original vertices, keeping its boundary triangles and the two faces used by the old visit. [Theorem 2.1](visibility.pdf#page=4) turns all these choices into one weighted matching. A compatible assignment gives the fewest cells and flips when the matching maximizes the number of three-cell rings it can remove. [Figure 2](visibility.pdf#page=6) shows why applying one flip can make the next possible.

**Should we cover as much volume as possible first?** Fix a viewpoint. Call a crossing forward if you move from the viewpoint’s side of a shared triangle to the far side. Two 14-vertex solids have the same best forward fraction, **47/48**, over all meshes and views. On the first, every best walk has a one-flip repair. On the second, none can be repaired one visit at a time. The best fraction that allows such a repair is **35/36**. Both solids have complete walks with just one backward step.

[Figure 4](visibility.pdf#page=13) shows how the same missed volume can touch two consecutive visits or two far apart. [Theorem 6.1](visibility.pdf#page=14) gives the exact optima after any projective change of coordinates finite on the second solid. On the first solid, a small motion preserving every labeled facet can allow a fully forward traversal. Three cells flatten at the limit.

[LaTeX](visibility.tex) · [arXiv source](visibility-arxiv.tar.gz) · [Independent searches and Lean scope](visibility/) · [Six-site example](visibility/sequential.py) · [Sixteen maximizing orders](visibility/maxima.txt)

**[Adjacent end faces in a cone on a disk with two interior vertices](adjacent-rim.pdf)** · 15 pages · 4 figures

Suppose the rim has no chord and all edges at the two interior vertices are actual polytope edges. A single visit can always enter and leave by any two consecutive rim sides up to size seven, or nine when no four vertices are coplanar. At every larger size there is an obstruction. For a convex projected disk the answer is yes at every size, even with straight corners. In the [obstructing examples](adjacent-rim.pdf#page=9) the entire surrounding solid admits a traversal for every pair of ends at its triangular opening.

[LaTeX](adjacent-rim.tex) · [arXiv source](adjacent-rim-arxiv.tar.gz) · [Checks and Lean scope](adjacent-rim/)

### How much of the five-sided problem is proved?

First solve any smaller four-sided regions that can provide all eight ways of joining their sides. Draw each of these regions as one quadrangle. The triangles left over are called **ordinary**. A direct solution keeps their cells and joins paths using the available connections inside the quadrangles. The following results use the precise degree and short-cycle conditions of the [pentagonal reduction](pentagonal-reduction.pdf#page=2).

**[Extending forest colorings and routing paths through pentagonal regions](forest-extensions.pdf)** · 28 pages · 9 figures

A red and blue coloring describes which sides the walk crosses. If each color induces a forest, its connections can be made into one circuit after the prescribed ends are joined outside. This works for all twenty requests through nine ordinary triangles, with no bound on the number of quadrangles. At eleven triangles [one request can fail directly](forest-extensions.pdf#page=24). An exchange restores it in every admissible geometry. A second example loses a two-path request as well.

The underlying graph theorem permits a prescribed coloring on part of a graph and a list of allowed colors elsewhere. If the degree of each uncolored vertex is at most twice its list size, a polynomial algorithm decides extension to induced forests. A second version allows only specified triangles as monochromatic cycles and minimizes their number. The [nested examples](forest-extensions.pdf#page=17) have unbounded size and depth.

[LaTeX](forest-extensions.tex) · [arXiv source](forest-extensions-arxiv.tar.gz) · [Algorithms and Lean scope](forest-extensions/) · [Two integer realizations](forest-extensions/example.py)

**[Pentagonal openings with quadrangular regions in Hamiltonian tetrahedralizations](square-forests.pdf)** · 20 pages · 6 figures

Place a temporary center in each solved quadrangle and a cap opposite the five rim vertices. Measure distance from the cap in this graph. If the sites at distance at least three induce a forest, all ten pairings of four sides and at least nine single pairs are possible. [Section 7](square-forests.pdf#page=16) explains when some cycles beyond the second layer can also be handled. The centers and cap aid the proof only.

[LaTeX](square-forests.tex) · [arXiv source](square-forests-arxiv.tar.gz) · [Checks](square-forests/)

**[Pentagonal insertions and Hamiltonian tetrahedralizations](pentagonal-insertions.pdf)** · 22 pages · 5 figures

In the [polygonal block setting](polygon-blocks.pdf), choose nonadjacent degree-five sites with exactly two neighbors in the first ring about the center. Each opening left by their removal can take a disk supplying all twenty requests. Any original triangle untouched by the removals can still be used as an opening with any pair of ends. [Section 8](pentagonal-insertions.pdf#page=18) gives a family beyond repeated joins of forest pieces. The integer example includes a quadrilateral facet and a walk through 153 cells.

[LaTeX](pentagonal-insertions.tex) · [arXiv source](pentagonal-insertions-arxiv.tar.gz) · [Checks and Lean scope](pentagonal-insertions/)

### Can different pieces use different centers?

**[Prescribed pairs and pentagonal gluing in Hamiltonian tetrahedralizations](pentagonal-gluing.pdf)** · 33 pages · 7 figures

[Figure 1](pentagonal-gluing.pdf#page=2) shows how the same four faces can require two different pairings. Suppose the graph is five-connected and the vertices beyond two steps from one center induce a forest. At any vertex where five triangular facets meet and there are no other incident facets, we can request any two for the ends of a walk. We can also request two paths covering the cells, with either noncrossing pairing of any four facets. The chosen mesh can depend on the request.

Cut out the stars of independent degree-five vertices in a triangulated sphere, leaving five-sided openings. Each can be filled with another piece that supplies all twenty requests. For a tree of such gluings the center can change from piece to piece. In the [binary trees](pentagonal-gluing.pdf#page=28), the original cone serves 10 choices at height zero, 16 at height one and all 20 thereafter. At height two or more, every choice of a single center leaves a five-cycle beyond two steps.

[Section 10](pentagonal-gluing.pdf#page=25) treats polygonal facets and triangular sections. The host can use the [simple-polytope](simple/) or [two-plane](two-plane-join.md) construction. Only the visit to the host cell against the section changes.

[LaTeX](pentagonal-gluing.tex) · [arXiv source](pentagonal-gluing-arxiv.tar.gz) · [Checks and Lean scope](pentagonal-gluing/) · [Integer examples](pentagonal-gluing/branching.py)

### When is a drawing of the connections enough?

**[Five tree deletions and prescribed paths in a pentagonal disk](five-trees.pdf)** · 15 pages · 5 figures

Suppose the facets missing a vertex form a disk with a five-sided rim. Require every set of at least two vertices of the disk to span at most twice its size minus three edges. Two features decide whether cones from that vertex can supply all twenty choices. An edge joining nonconsecutive rim vertices prevents it, as does an interior vertex with four or more rim neighbors. If neither occurs, every choice works. With at least two far facets a cycle is possible too.

[Figure 5](five-trees.pdf#page=14) explains the limit. The left drawing uses real polygonal facets. The right drawing shows why grouping two triangles in different planes does not give the same freedom. In the 12-vertex example, all 64 cone meshes together serve all twenty requests. The best individual mesh serves nineteen.

[LaTeX](five-trees.tex) · [arXiv source](five-trees-arxiv.tar.gz) · [Checks and Lean scope](five-trees/) · [Cone enumeration](five-trees/tube.py)

### What if a single tetrahedron has to stay?

**[Retaining one tetrahedron in a Hamiltonian tetrahedralization](one-retained.pdf)** · 21 pages · 8 figures

A cone already gives a walk. Change only the exit face. In a family with $57k+23$ vertices, keeping one specified tetrahedron forces the loss of at least $2k$ original cells. Exactly $k$ flips suffice, and the paper counts every minimizing mesh. These results hold in every convex realization of the graph.

Without that requirement, the coordinates matter. For one realization, a single flip suffices even if any one other original cell must stay. For another the optimum is still $k$ flips. Forbidding the specified cell in this second realization raises the cost to $15k+4$ flips. [Figure 8](one-retained.pdf#page=17) shows why the whole ring around an edge has to go.

[LaTeX](one-retained.tex) · [arXiv source](one-retained-arxiv.tar.gz) · [Checks and Lean scope](one-retained/) · [Two realizations](one-retained/erase.py)

### How far can the distant vertices extend?

**[Hamiltonian tetrahedralizations with polygonal blocks beyond two layers](polygon-blocks.pdf)** · 19 pages · 7 figures

In a five-connected polytope set aside everything within distance two of a chosen vertex. Look at the maximal parts of the remaining graph that stay connected when any one vertex is deleted. These are its blocks of order at least three. In each block with four or more vertices, require each vertex to have at least three neighbors outside that block. Count these neighbors in the original graph. Then a traversal exists.

[Figure 1](polygon-blocks.pdf#page=2) shows the gain. Four quadrilaterals surround an octagon. Every center leaves a four-cycle, so the [triangular cactus test](blue-cacti.pdf) always fails. The construction gives a walk through all 153 cells. The proof tracks seven contacts at a diagonal. It also permits a first step across a whole facet and gives prescribed ends after strict stacking on a triangular facet.

[LaTeX](polygon-blocks.tex) · [arXiv source](polygon-blocks-arxiv.tar.gz) · [Checks and Lean scope](polygon-blocks/) · [81-vertex example](polygon-blocks/example.py)

### Which choices at a pentagon suffice?

**[Pentagonal openings and Hamiltonian tetrahedralizations of convex three-polytopes](pentagonal-reduction.pdf)** · 21 pages · 10 figures

A passage through a five-sided opening may need one path or two. There are ten choices of a single pair of sides and ten noncrossing ways to pair four sides. Section 3 identifies exactly what survives every permitted sequence of two elementary gluing operations. All ten choices for two paths are needed. For each side, remove it from the cyclic order. Of the other four, no two consecutive ones can both be unavailable as its partners. Each minimal list has 17 choices, and there are 15 such lists. Choosing 17 arbitrarily need not work.

Can the remaining pentagonal pieces always supply one of these lists? In the additional cases with straight angles from polygonal facets, can one find even one pair of ends? Section 6 exhibits a 17-vertex example where changing two tetrahedra to three supplies the missing pair at a four-sided opening.

[LaTeX](pentagonal-reduction.tex) · [arXiv source](pentagonal-reduction-arxiv.tar.gz) · [Checks and Lean scope](pentagonal-reduction/) · [Exact example](pentagonal-reduction/family.py)

### Can we arrange a single visit to each large piece?

**[Contracting vertex stars in Hamiltonian tetrahedralizations](contracted-stars.pdf)** · 20 pages · 11 figures

Group the triangles at selected vertices into disks. Short cycles of lengths five and six determine when the graph of the resulting pieces has the connectivity required by the theorem. There is also a geometric test for inserting missed triangles. In one family every independent selection passes the connectivity test, yet at least two more blocked triangles per repeated unit escape the selected disks. The original cone still gives all three possible traversals at the opening.

On a polytope with 211 vertices, three flips give a single 416-cell mesh serving all ten pairs of end faces at one vertex. Keeping the specified interfaces, six is the smallest possible number of old cells lost to obtain such a common mesh.

[LaTeX](contracted-stars.tex) · [arXiv source](contracted-stars-arxiv.tar.gz) · [Checks and Lean scope](contracted-stars/) · [Geometric check](contracted-stars/solid.py)

### What if the distant vertices form triangles?

**[Hamiltonian tetrahedralizations with triangular cacti beyond two layers](blue-cacti.pdf)** · 26 pages · 9 figures

A graph is five-connected if it has at least six vertices and deleting any four leaves it connected. Choose a starting vertex in the original edge graph. Set aside that vertex, all the other vertices on its facets and every neighbor of one of those vertices. If every simple cycle left has three sides, the polytope has a traversal. This includes trees and collections of triangles meeting at vertices.

[Figure 1](blue-cacti.pdf#page=2) shows why this is stronger than the test for forests. The input has 42 vertices and four quadrilateral facets. [Figure 5](blue-cacti.pdf#page=11) shows a place where a direct change can fail because points line up. The proof supplies two paths even then. The cactus in the [earlier paper on cactus duals](cactus-meshes.pdf) was a condition on an existing mesh.

[Corollary 10.1](blue-cacti.pdf#page=23) attaches such a region across a triangular section bounded by true edges. The change keeps all the host tetrahedra except the one at the section and uses its prescribed entry and exit faces.

[LaTeX](blue-cacti.tex) · [arXiv source](blue-cacti-arxiv.tar.gz) · [Checks and Lean scope](blue-cacti/) · [Integer example](blue-cacti/example.py)

### Why keep track of two paths?

**[Hamiltonian tetrahedralizations of five-connected polytopes with a forest outside a two-step neighborhood](blue-forests.pdf)** · 23 pages · 11 figures

Start at one vertex and mark every vertex at distance at most two, using actual edges. In a five-connected graph the remaining vertices can form branching trees. As long as they contain no cycle, the answer is yes. The proof also works if the first step can cross a facet and the second follows an edge. The graph radius can be arbitrarily large.

[Figure 2](blue-forests.pdf#page=5) shows where a vertex of degree five can be found. There are ten ways to choose two of its incident faces. If the walk has to visit the region twice, the same four faces can be paired in two different noncrossing ways. The proof handles both. [Figure 3](blue-forests.pdf#page=6) shows how to visit a missed tetrahedron. The change also works when the two far triangles are coplanar. [Figure 10](blue-forests.pdf#page=19) shows a use of the prescribed faces. One can replace a single visit by a whole piece across a triangular section whose sides are true edges.

[LaTeX](blue-forests.tex) · [arXiv source](blue-forests-arxiv.tar.gz) · [Checks](blue-forests/) · [What Lean proves](blue-forests/LEAN.md)

**[Crossings between layers in Hamiltonian tetrahedralizations](bent-layers.pdf)** · 20 pages · 10 figures

Look at [the two paths in the same mesh](bent-layers.pdf#page=2). With their ends on opposite sides, five crossings of each middle interface are necessary. With both ends free, four suffice. [Figure 7](bent-layers.pdf#page=11) shows how two disjoint paths carry the walk through a layer.

Theorem 1.1 lets us choose the coning vertex too. For every integer $s\ge 2$ it gives a five-connected simplicial example on $36s+790$ vertices. There are six fixed boundaries between layers. In every traversable vertex cone, every traversal crosses some boundary at least $2s+1$ times and makes at least $8s+12$ crossings in total. One traversal attains both bounds. Other meshes need not have those six boundaries.

[LaTeX](bent-layers.tex) · [arXiv source](bent-layers-arxiv.tar.gz) · [Checks](bent-layers/) · [862-vertex example](bent-layers/coordinates.py)

### Can we go beyond two steps?

**[Hamiltonian tetrahedralizations with an independent third layer](deeper-layers.pdf)** · 24 pages · 10 figures

Start at one vertex and go up to three steps along the original edges. If every vertex can be reached and no two vertices needing three steps are neighbors, every simplicial convex realization has a traversal. There is no degree bound. [Figure 6](deeper-layers.pdf#page=10) shows how the three rows of contacts fit together. [Figure 9](deeper-layers.pdf#page=21) gives a case where changing just the inner five triangles misses a required connection. Allow one neighboring triangle to change as well and the connection becomes possible.

A marked version works for polygonal facets if no two vertices in the third layer share a facet. It gives a cycle and the choice of two end faces for a strict stack on a triangular facet through the center. For the unmarked result with polygonal facets see the additional hypothesis of Corollary 8.3.

[LaTeX](deeper-layers.tex) · [arXiv source](deeper-layers-arxiv.tar.gz) · [Checks](deeper-layers/) · [Independent calculation](deeper-layers/VERIFICATION.md)

**[Changing centers at four-cycle cuts in Hamiltonian tetrahedralizations](changing-centers.pdf)** · 17 pages · 7 figures

What if there is no good starting vertex for the whole polytope? Split a four-connected triangulated sphere at separating four-cycles. A temporary point at a quadrangular opening lets us measure distances inside each piece. On each final piece with at least six original sites, find one point within two edges of every original site. The choice can differ from piece to piece. Only original vertices are used in the tetrahedra.

[Figure 1](changing-centers.pdf#page=2) shows why specifying a pair of ends is sometimes insufficient. There are two different ways for a walk to pass through the same region twice. [Figure 7](changing-centers.pdf#page=16) shows how to make the pieces as large and the chain as long as desired. The theorem gives a traversal in every simplicial convex realization. The paper states the fan condition for the same argument on polygonal facets.

[LaTeX](changing-centers.tex) · [arXiv source](changing-centers-arxiv.tar.gz) · [Checks](changing-centers/) · [What Lean proves](changing-centers/LEAN.md)

### How far can one vertex reach?

**[Hamiltonian tetrahedralizations of convex three-polytopes of graph radius at most two](radius-two.pdf)** · 23 pages · 10 figures

Start at a vertex on the solid. Mark its neighbors, then their neighbors. Use only edges of the original solid. If this marks every vertex besides the start, a tetrahedralization with a walk through all its cells exists. You need just **one** such start. The degrees and the number of vertices are unrestricted.

[Figure 1](radius-two.pdf#page=2) shows how two paths join when we put one triangle back. A subtler choice comes up when a flat face straddles the cut. [Figure 5](radius-two.pdf#page=13) tracks whether the earlier walk crosses a particular triangle. [Figures 9 and 10](radius-two.pdf#page=19) show how to insert the opened cycle without losing the required contacts. [Page 21](radius-two.pdf#page=21) treats a tree of pieces with different centers and gives the [ten-vertex example](radius-two/wheel.md).

[LaTeX](radius-two.tex) · [arXiv source](radius-two-arxiv.tar.gz) · [Checks](radius-two/) · [What Lean proves](radius-two/formal.md)

### What must the two ends do?

**[Mixed wedges and Hamiltonian tetrahedralizations of convex three-polytopes](mixed-wedges.pdf)** · 23 pages · 8 figures

Choose a vertex and remove it together with every vertex sharing a facet with it. How many edges of the remaining graph have to go to make it a forest? If the answer is at most two, the polytope has a traversal. Three are allowed if the graph is connected.

[Figure 1](mixed-wedges.pdf#page=2) shows a family for which the walk can even close. Each cycle needs two consecutive vertices whose attached branches are trees, or three consecutive vertices for a quadrilateral. The remaining graph must be nonempty and connected, each edge in at most one cycle. [Figure 8](mixed-wedges.pdf#page=20) shows why the branches matter. Every available corner has a tree attached.

[LaTeX](mixed-wedges.tex) · [arXiv source](mixed-wedges-arxiv.tar.gz) · [Checks](mixed-wedges/)

**[Joining two four-cell stars in Hamiltonian tetrahedralizations](paired-seams.pdf)** · 20 pages · 3 figures

Imagine two paths that must survive a local change. Four specified triangles are their ends. To get a single cycle each new passage must join different paths. [Figure 1](paired-seams.pdf#page=2) marks the four contacts. A strict crossing under the hypotheses of Theorem 2.1 needs exactly three flips. [Figure 3](paired-seams.pdf#page=15) shows a flat case where neither diagonal works. If we free the ends, this same example has a walk.

[LaTeX](paired-seams.tex) · [arXiv source](paired-seams-arxiv.tar.gz) · [Checks](paired-seams/)

**[Degree-four insertion and Hamiltonian tetrahedralizations of four-connected polytopes](four-connected-loss.pdf)** · 21 pages · 8 figures

One new vertex hides two neighboring triangles. Allow every tetrahedron on their common edge to change at no cost. Even then, in examples with $58k+54$ vertices, at least $3k$ old tetrahedra elsewhere must disappear for a path, and $6k$ for a cycle. Both numbers are attained while keeping the entire set on that edge. [Table 1](four-connected-loss.pdf#page=2) compares these costs with the cost of prescribing an endpoint before the insertion.

[LaTeX](four-connected-loss.tex) · [arXiv source](four-connected-loss-arxiv.tar.gz) · [Checks](four-connected-loss/)

### How much of a walk can we keep?

**[Windows and pinches in Hamiltonian tetrahedralizations](window-meshes.pdf)** · 23 pages · 10 figures

Count the interior edges in each tetrahedron of one mesh. If every count is at most two, the polytope has a traversal using at most $2n-7$ tetrahedra on its $n$ vertices. A diagonal drawn on a polygonal facet does not count. If the original dual contains a cycle the new traversal can close.

[Figure 1](window-meshes.pdf#page=2) shows why two edges meeting at a vertex need extra work. The rings around them share two cells and the triangle between them. The two cells can have a nonconvex union. [Figure 4](window-meshes.pdf#page=9) distinguishes the geometric possibilities. A piece with this property can replace one visit across a full triangular section in any traversed host. This extends the cactus result below.

[LaTeX](window-meshes.tex) · [arXiv source](window-meshes-arxiv.tar.gz) · [Checks](window-meshes/)

**[Prescribed turns in matched subdivisions and Hamiltonian tetrahedralizations](cap-turns.pdf)** · 17 pages · 4 figures

Join tetrahedra and bipyramids along triangles. Select edges so that no two selected edges belong to the same triangle on the resulting boundary. At each selected edge replace the two neighboring triangles by a strip with two rows. The paper also allows the two triangles to form a quadrilateral facet. Every convex realization has a traversal.

At a triangular opening we can ask which two sides the walk uses. The [three disks in Table 2](cap-turns.pdf#page=13) are the smallest in the stacked family where one, two or all three choices fail on the original cones. All three choices can be restored in the largest example with one flip for the requested pair. A second calculation finds the same minima by [coloring the disk](cap-turns/coloring.md).

[LaTeX](cap-turns.tex) · [arXiv source](cap-turns-arxiv.tar.gz) · [Checks](cap-turns/)

**[Vertex insertion and the cost of preserving a Hamiltonian tetrahedralization](branching-edges.pdf)** · 16 pages · 6 figures

When new vertices are added, count the connected groups they form using just the original edges of the final polytope. Suppose there are $m$ groups, $b$ earlier cells disappear and the walk spends $s$ separate intervals outside the earlier mesh. Then $m\le 2b+s$ if any earlier cell survives. Add one to the right side if none survives. Both bounds are sharp.

[Figure 4](branching-edges.pdf#page=7) shows a construction at two adjacent faces that creates eight more places to repeat it. The resulting polytopes have no separating triangle. Even the best vertex order forces a cost $b+s$ growing at least logarithmically at some stage. A matching order keeps the cost logarithmic and has a cyclic walk at every stage from six vertices on.

[LaTeX](branching-edges.tex) · [arXiv source](branching-edges-arxiv.tar.gz) · [Checks](branching-edges/)

### When can a branch replace one visit?

**[Hamiltonian tetrahedralizations from cactus duals](cactus-meshes.pdf)** · 16 pages · 8 figures

Picture four loops, each attached at a different corner of a square. A walk that enters one of these loops cannot leave it without revisiting the corner. With just two ends to spend, the walk cannot visit all four loops. [Figure 1](cactus-meshes.pdf#page=2) shows the obstruction.

The way out is to change the tetrahedra. Suppose any two simple cycles of the dual meet in at most one cell. Such a graph is called a **cactus**. On $n$ vertices the paper constructs a new mesh with a walk through at most $2n-7$ cells. If the original dual had any cycle, the new walk closes. [Figure 5](cactus-meshes.pdf#page=8) shows the two kinds of passage used in the proof.

A plane may cut off a piece of this kind along a triangle with three original vertices. Then the walk through the other side can stay in place except at the one cell against the triangle. The replacement keeps the faces where the walk enters and leaves that cell. This also works for polygonal facets.

[LaTeX](cactus-meshes.tex) · [arXiv source](cactus-meshes-arxiv.tar.gz) · [Checks](cactus-meshes/)

**[Hamiltonian passages through tetrahedra over a simple polygon](fan-patches.pdf)** · 23 pages · 6 figures

Project a patch of triangles from the vertex used to cone them. Suppose the polygon in that view can be triangulated as a single strip between the required sides. With at most six sites a passage exists in space if the far diagonals may be chosen. A seven-site example strands four cells after two forced steps.

How quickly can we repair a fan of tetrahedra with both contacts at one end? In the example with sixteen sectors on the moment curve, fifteen flips are enough and every such repair takes at least five rounds. Finishing in four rounds takes exactly eighteen flips.

[LaTeX](fan-patches.tex) · [arXiv source](fan-patches-arxiv.tar.gz) · [Checks](fan-patches/)

### When can the paths close?

Think of a bipyramid with two tips, one above the rim and one below. Its rim is a cycle of edges in space. Each rim edge belongs to two triangles, one at either tip. Mark that edge when a path outside the bipyramid already connects these triangles. We need to keep every such path as a single interval of our walk.

**[Closing prescribed exterior paths around a bipyramid](paired-cycles.pdf)** · 26 pages · 7 figures

With the ends free, the paths always fit. [Figure 6](paired-cycles.pdf#page=19) shows how far apart two visits can be when the line between the tips must stay. To close the walk we have to use both contacts of every path. A flat rim then permits at most two marks. A nonplanar rim with at least seven sites permits all its sides to be marked, or any subset.

Why does it matter which site lies off the plane? Mark all but one side of a heptagon. [Figure 4](paired-cycles.pdf#page=13) shows a cut that works when the off-plane site is 2. It divides the rim into a pentagon and a quadrilateral. When the off-plane site is 3, every cut of this kind that puts the vacancy on the quadrilateral leaves a flat piece on one side. Closing then needs four tetrahedra that use neither tip, one more than before. [Figure 7](paired-cycles.pdf#page=23) shows how to use a cycle to shorten part of a larger fan and still know its two end faces.

[LaTeX](paired-cycles.tex) · [arXiv source](paired-cycles-arxiv.tar.gz) · [Exact algorithms](paired-cycles/) · [Lean proofs](paired-cycles/lean/)

**[The span of paired contacts in a Hamiltonian tetrahedralization](vertical-span.pdf)** · 16 pages · 7 figures

In a fan along a boundary edge, one path already joins the two ends. Suppose the other paths again pair the side triangles at individual positions. If the first and last marks span $L$ positions, including both marks, the minimum number of extra tetrahedra is $\max(0,L-2)$. [Figure 1](vertical-span.pdf#page=2) shows why two distant marks cost four changes. [Figure 5](vertical-span.pdf#page=9) shows a tradeoff between inserting fewer new cells and keeping more old ones.

[LaTeX](vertical-span.tex) · [arXiv source](vertical-span-arxiv.tar.gz) · [Checks and Lean proofs](vertical-span/)

**[Adding an edge at a prescribed vertex of a pulling tetrahedralization](prescribed-exits.pdf)** · 15 pages · 6 figures

Start with a cone mesh of a polytope of minimum vertex degree four. Choose a vertex other than the apex that some cell misses. At most two moves suffice to add an edge there. The construction tells us exactly where a walk must enter and leave the changed region. [Figure 6](prescribed-exits.pdf#page=14) shows the difference between keeping the whole outside order and keeping just its two end faces.

[LaTeX](prescribed-exits.tex) · [arXiv source](prescribed-exits-arxiv.tar.gz) · [Checks](prescribed-exits/)

### Can the repair stay inside one region?

It depends on the shape of the region and on which faces the walk must keep. A **star** is the collection of tetrahedra containing a fixed edge. Look along that edge. If it lies on the boundary, the cells appear in a fan with two ends. Around an interior edge they form a ring. The vertices other than the two ends of the edge form its **rim**.

**[When one path joins both ends of a fan](axial-ends.pdf)** · 10 pages · 2 figures

A convex fan of $m$ cells can accommodate a returning exterior path and arbitrary disjoint pairs of lateral triangles. At most $2m-1$ new cells suffice. In a second example all eight exterior cells have to stay. [Figure 2](axial-ends.pdf#page=8) shows why moving a single rim vertex determines whether we can dispense with the central edge.

[LaTeX](axial-ends.tex) · [arXiv source](axial-ends-arxiv.tar.gz) · [Checks](axial-ends/)

**[Opposite faces on one rim edge](opposite-stars.pdf)** · 9 pages · 2 figures

Suppose the walk must enter and leave across the two triangles over the same rim edge. Keeping the central edge makes the passage impossible. When the two views from its ends admit the stated dissection into triangles and quadrilaterals, a counting test gives the minimum cost. In [Figure 1](opposite-stars.pdf#page=5), the two views need different diagonals. Using the same one closes a cycle too early.

[LaTeX](opposite-stars.tex) · [arXiv source](opposite-stars-arxiv.tar.gz) · [Checks and Lean proof](opposite-stars/)

**[What if every cycle visits the same star?](nonconvex-stars.pdf)** · 12 pages · 3 figures

A convex polytope can have a nonconvex edge star. In the examples on $14k+6$ vertices, a single path costs at least $k-2$ cells outside the star even if the entire star can change for free. A spanning cycle costs $k$. Both bounds are attained. [Figure 3](nonconvex-stars.pdf#page=8) shows how losing one exterior cell lets the walk absorb a cycle.

[LaTeX](nonconvex-stars.tex) · [arXiv source](nonconvex-stars-arxiv.tar.gz) · [Checks](nonconvex-stars/)

**[The cost of keeping a central bipyramid](checkerboard-caps.pdf)** · 13 pages · 5 figures

Three arms meet at a central cell in each attachment. A walk must end in that attachment or the mesh must change. [Figure 1](checkerboard-caps.pdf#page=2) gives two repairs. One stays outside the bipyramid, while the other crosses its boundary. For one path, keeping the bipyramid as a union of cells doubles the least exterior loss from $k-2$ to $2(k-2)$. The construction includes examples with quadrilateral facets.

[LaTeX](checkerboard-caps.tex) · [arXiv source](checkerboard-caps-arxiv.tar.gz) · [Checks](checkerboard-caps/)

**[Changing the apex cannot save every blocked wall](all-apices.pdf)** · 16 pages · 5 figures

Join one vertex, the apex, to the triangles on the far boundary. A wall is blocked if the two projected triangles next to it fail to form a strictly convex quadrilateral. Some polytopes force every traversal to lose linearly many such walls, even after optimizing the initial apex and the choices of facet diagonals. Two rounds of changes suffice on the examples. [Figure 5](all-apices.pdf#page=14) shows the count for seven attached pieces. The result also covers a spanning cycle, with different minima.

[LaTeX](all-apices.tex) · [arXiv source](all-apices-arxiv.tar.gz) · [Checks](all-apices/)

### How many exterior paths can we keep?

Suppose the walk is already drawn outside a convex piece. Each stretch of the walk outside that piece starts and ends at triangular faces. Replace each stretch by a square, with one line to the tetrahedron at each of its two faces. The circles in the drawing are the tetrahedra of one filling. A line between circles means a shared triangular face.

![Six square nodes meet six circular nodes. The left graph cannot be traversed. The right graph highlights a traversal after removing square 3.](figures/contacts.png)

**Why the walk fails on the left.** An interior square on a walk uses two lines. At most two squares can be ends, so visiting all six needs at least ten lines between circles and squares. Each small-letter circle has just one square neighbor. Each capital-letter circle can use at most two such lines. Together they can supply at most $3+6=9$.

**What changes on the right.** Leave out square 3. Read the heavy line as $1,u,w,v,2,V,4,U,6,W,5$. The same graph works after any single omission. The [short check](figures/contacts.py) reconstructs both drawings from the tetrahedron labels. The numbers in this figure label the pairs at edges AC, AD, CD, AB, BD and BC in that order.

A different filling could change the count. For [one explicit set of eight vertices](exterior-paths/lean/README.md), the paper excludes **every** filling with these six pairs. In a convex example with fourteen vertices the pairs are six actual paths of two cells each. Every choice of eleven of the twelve cells can stay, while keeping all twelve is impossible. A path exists after the change. The example rules out a requirement to preserve all exterior cells.

### Several paths already meet the boundary

**[How many prescribed paths can we keep?](exterior-paths.pdf)** · 21 pages · 7 figures

Every pairing of true triangular facets works through seven vertices. At eight vertices there are exactly two exceptions to check, up to relabeling. In a tetrahedron with one tip stacked over each face, the test uses the signs of oriented volumes. When the exceptional pairing works, it forces one particular mesh of 15 cells. In an octahedron with tips on opposite faces, the exceptional pairing fails exactly when the three long diagonals meet in one point.

[LaTeX](exterior-paths.tex) · [arXiv source](exterior-paths-arxiv.tar.gz) · [Checks](exterior-paths/)

**[Filling a bipyramid](paired-fans.pdf)** · 12 pages · 3 figures

For a convex simplicial bipyramid every pairing works, whatever the rim length. In one alternating arrangement no triangulation shared by the two cones works. Filling around the line between the poles then gives a cycle.

[LaTeX](paired-fans.tex) · [arXiv source](paired-fans-arxiv.tar.gz) · [Checks](paired-fans/)

**[When two contacts lead to the same tetrahedron](paired-ears.pdf)** · 16 pages · 5 figures

Using both contacts closes a cycle before we can visit the other cells. The replacement in this paper brings the two exterior cells into the visit through the remaining faces of the tetrahedron. Several replacements can be made together under explicit incidence and visibility conditions.

[LaTeX](paired-ears.tex) · [arXiv source](paired-ears-arxiv.tar.gz) · [Checks](paired-ears/)

**[Joining two cycles along a boundary edge](local-mergers.pdf)** · 12 pages · 3 figures

The tetrahedra containing an edge form its star. If several passages through a suitable convex star belong to different cycles, at most five local flips suffice to join two cycles while preserving every exterior contact. The theorem requires at least three passages and excludes four consecutive coplanar rim vertices. A separate test treats two passages.

[LaTeX](local-mergers.tex) · [arXiv source](local-mergers-arxiv.tar.gz) · [Checks](local-mergers/)

### Finding the missing connections

**[Crossing a band of triangles](annular-stars.pdf)** · 27 pages · 10 figures

Two polygonal disks in the projection are joined by a band of triangles. The positions where the band widens determine which turns can be made at the opening under the paper’s hypotheses. Replacing an entire edge star can accommodate many consecutive missing cells, even when no first exchange is available there.

[LaTeX](annular-stars.tex) · [arXiv source](annular-stars-arxiv.tar.gz) · [Checks](annular-stars/)

**[Choosing the ends at a quadrilateral opening](face-choices.pdf)** · 16 pages · 4 figures

A coloring of the boundaries of the pieces prescribes which contacts must be joined inside each one. For the even case in the paper, any two distinct ends can be chosen. The construction permits polygonal facets and arbitrarily many qualifying hexagons, each containing two adjacent vertices of degree five.

[LaTeX](face-choices.tex) · [arXiv source](face-choices-arxiv.tar.gz) · [Checks](face-choices/)

**[Joining cycles at a leaf](contour-leaves.pdf)** · 21 pages · 5 figures

Color the vertices in two colors, so each triangle has both. Drawing a line across each triangle between its two sides with unlike ends gives disjoint closed curves. The paper uses a vertex with just one neighbor of its own color to join two curves. The criterion covers a prescribed passage under a degree bound on the single-color cycles and the projection hypotheses.

[LaTeX](contour-leaves.tex) · [arXiv source](contour-leaves-arxiv.tar.gz) · [Checks](leaf-switches/)

**[Choosing a cut by logical clauses](bipolar-cuts.pdf)** · 28 pages · 5 figures

Direct the retained sides from a single source to a single sink without directed cycles. For any such fixed bipolar orientation, the algorithm chooses a cut and convex pieces to absorb the missed triangles in linear time. Finding a suitable orientation and retained sides in general is a separate question.

[LaTeX](bipolar-cuts.tex) · [arXiv source](bipolar-cuts-arxiv.tar.gz) · [Checks](bipolar/)

**[Walking in angular order around an edge](angular-turns.pdf)** · 17 pages · 5 figures

Suppose the other vertices form a boundary path in their order about the edge. One sufficient test is that every successive pair contains a neighbor of the same chosen end of the edge. The construction gives the two incident triangles as end contacts and permits polygons under the stated support condition.

[LaTeX](angular-turns.tex) · [arXiv source](angular-turns-arxiv.tar.gz) · [Checks](angular-turns/)

**[What a path on the surface gives inside](three-links.pdf)** · 23 pages · 8 figures

A cubic polyhedral graph made bipartite by deleting at most three edges has a Hamiltonian path. A stronger cycle statement applies to certain placements of three exceptions. It yields a mesh when the polytope is simplicial and its odd-degree vertices are one vertex and three of its neighbors. An arbitrary boundary path need not supply the interval needed to cone to a vertex.

[LaTeX](three-links.tex) · [arXiv source](three-links-arxiv.tar.gz) · [Checks](three-links/)

### How far a repair may have to reach

**[Counting the cells that must change](retained-cones.pdf)** · 15 pages · 4 figures

Stack over one triangle and join the new vertex to all the other triangles. In an infinite family, exactly $2k$ such tetrahedra have to change for a prescribed pair of ends. With both ends free the minimum drops to $2k-4$. The lower bounds allow every filling.

[LaTeX](retained-cones.tex) · [arXiv source](retained-cones-arxiv.tar.gz) · [Checks](retained-cones/)

**[Repairing one omission](one-omission.pdf)** · 26 pages · 6 figures

Even a walk missing just one cell can require a repair reaching a distance proportional to the number of vertices. The paper first asks which cells must disappear to change the tetrahedron at a given face. It then uses that answer to prove sharp distance bounds under specified repair conditions.

[LaTeX](one-omission.tex) · [arXiv source](one-omission-arxiv.tar.gz) · [Checks](one-omission/)

**[Loss outside the visible edge](exterior-loss.pdf)** · 11 pages · 3 figures

Inserting a vertex beyond two triangles may force changes far from their common edge. In rational examples on $9k+27$ vertices, at least $k$ old cells outside the edge star must change, even if the entire star can be replaced for free. A construction attains the bound.

[LaTeX](exterior-loss.tex) · [arXiv source](exterior-loss-arxiv.tar.gz) · [Checks](exterior/)

**[Trading exterior pairs for interior sections](paired-sections.pdf)** · 17 pages · 5 figures

One family allows a path keeping every exterior pair, or a path keeping every specified triangular section. If all pairs must stay, only two of the sections can remain. The lower bound permits nonregular meshes.

[LaTeX](paired-sections.tex) · [arXiv source](paired-sections-arxiv.tar.gz) · [Checks](paired-sections/)

**[The cost of every prefix](prefix-loss.pdf)** · 7 pages · 2 figures

Track how many old tetrahedra disappear and how many separate stretches of the final walk pass through new cells. For stacked polytopes a suitable order keeps the sum logarithmic at every prefix. Some stacked polytopes force that order of growth for every vertex order.

[LaTeX](prefix-loss.tex) · [arXiv source](prefix-loss-arxiv.tar.gz) · [Checks](prefix-loss/)

**[A trail that may visit a cell twice](placing-trails.pdf)** · 8 pages · 2 figures

Starting with seven vertices in general position, a placing construction gives a spanning closed trail at every subsequent stage. Each cell is visited once or twice and each boundary cell once. The permission to return to an interior cell is essential to the scope of this result.

[LaTeX](placing-trails.tex) · [arXiv source](placing-trails-arxiv.tar.gz) · [Checks](placing-trails/)

### Can one mesh work for every choice of ends?

Imagine building the replacement **before** learning which two faces the walk will need. There are three possible pairs. The tetrahedra must stay the same, but the walk may change. [Figure 1](three-turns.pdf#page=2) shows the choices.

Call the triangular facet at the cut the **opening**. The other facets of the incoming piece can be polygons. The opposite vertex of the old cell lies beyond the opening and strictly inside every other supporting halfspace of the piece. Joining that vertex to the far triangles gives the **cone mesh**. The next two papers show how to replace a few of those cells.

**[One mesh for three pairs of end faces](three-turns.pdf)** · 34 pages · 11 figures

Theorem 9.1 preserves every Hamiltonian walk of the host mesh. Its hypothesis concerns the incoming piece. The paper treats a list of 207 triangulated spheres with no Hamiltonian cycle in their triangle duals. Every one of the 10,252 labeled choices of opening works when realized as a triangular facet. One local change suffices for one specified pair. Two suffice for all three pairs together, even after replacing disjoint pairs of adjacent triangles by strips with any odd numbers of columns. [Figure 6](three-turns.pdf#page=13) shows how a missing triangle can move within a strip.

![Five sites in central projection. The dashed segment misses the blue edge on the left, reaches its endpoint in the middle and crosses it strictly on the right.](figures/transition.png)

In this [27-vertex example](three-turns.pdf#page=28) only the apex moves. Its position is $(1000,1874+t,1)$ for $0\le t\le1$. The alignment occurs at $\tau=1634296/2677179$. The pictures enlarge the motion and preserve the orientations of every triple shown. To make the second flip, the dashed segment must cross the blue segment **strictly inside both**. In the middle it hits the projection of vertex 12. The proposed replacement would contain a flat tetrahedron.

How many of the original 47 cells must disappear? Count over **all** meshes serving all three pairs. Before and at the alignment, the answer is four and 342 meshes achieve it. After the alignment, the answer is three and just one mesh achieves it. [Replay the six walks](three-turns/example.txt) using the [exact checks](three-turns/).

[LaTeX](three-turns.tex) · [arXiv source](three-turns-arxiv.tar.gz) · [Lean 4](lean/README.md#choosing-a-common-set-of-changes)

**[Strips of even or odd length](even-strips.pdf)** · 30 pages · 6 figures

Why does parity enter? The walk in [Figure 1](even-strips.pdf#page=5) changes rows once per column. An extra column changes where the walk exits. For the same 207 starting spheres, allow any mix of strip lengths. If $q$ strips are even, at most $q+1$ disjoint changes suffice for **one specified pair**, with the opening anywhere.

For one mesh serving **all three pairs**, put aside the strip containing the opening. If the opening is outside the strips, put aside any one even strip when present. With no even strip left, three changes suffice. If $r$ even strips remain, each with at least ten columns, $3+4r$ strict flips suffice in general position. The [eight-column example](even-strips.pdf#page=17) shows why a shorter strip can defeat the local replacement. It leaves the global choice of walk open.

[LaTeX](even-strips.tex) · [arXiv source](even-strips-arxiv.tar.gz) · [Checks](even-strips/)

### How can the two sides of a cut be joined?

**[Closing a strip between two polygons](closing-strips.pdf)** · 19 pages · 8 figures

Think of two triangulated polygons joined by rings of triangles. The [first picture](closing-strips.pdf#page=2) unfolds one ring. For circumference $m\ge6$, a band of $\min(3m,92)$ layers suffices to prescribe a turn in either end polygon. Twice as many allow the turn anywhere. The bound of 92 works for every circumference because we choose the path covers of the end polygons together. With fixed covers, the number and pairing of the crossings affect the answer.

[LaTeX](closing-strips.tex) · [arXiv source](closing-strips-arxiv.tar.gz) · [Checks and Lean 4](closing/)

**[Two rounds of flips](two-round-caps.pdf)** · 23 pages · 5 figures

Start with any triangulated sphere. Replace each face by a copy of the specified disk of 41 triangles. In every convex realization of this new boundary, coning from **any** vertex and applying at most two rounds of flips gives a cycle. [Figure 2](two-round-caps.pdf#page=6) shows how an omitted cell lets two walks become one. On an explicit family, every apex still needs two rounds even for a path.

[LaTeX](two-round-caps.tex) · [arXiv source](two-round-caps-arxiv.tar.gz) · [Checks](two-round-caps/)

**[Chambers in a triangulated sphere](chambers.pdf)** · 34 pages · 10 figures

A chamber is a disk of triangles whose interior must be visited through prescribed sides. [Figure 5](chambers.pdf#page=12) compares one visit and two disjoint visits. Theorems 4.1 and 4.3 insert four- and five-sided chambers under explicit conditions on their position and on which projected sides can be flipped. A second method at vertices of degree four repairs overlapping requests by first lengthening the walk ([Figure 10](chambers.pdf#page=31)).

[LaTeX](chambers.tex) · [arXiv source](chambers-arxiv.tar.gz) · [Checks](paired-chambers/)

**[Chambers of prescribed perimeter and depth](perimeter.pdf)** · 10 pages · 2 figures

In one layout the chambers can have independently chosen perimeters of six or more and arbitrarily many inner layers. The [construction](perimeter.pdf#page=6) puts a ring of new sites around a smaller polygon. It keeps track of the triangles needed at the entrances to each chamber. The paper supplies rational examples and specifies the conditions for a traversal.

[LaTeX](perimeter.tex) · [arXiv source](perimeter-arxiv.tar.gz) · [Checks](deep-chambers/)

### What does a fixed construction cost?

**[Two vertices and path covers](edge-budgets.pdf)** · 17 pages · 4 figures

Fix an edge and count the tetrahedra containing neither endpoint. How many must we allow to get a single walk? For each $k\ge4$, the answer is exactly $k-2$ on examples with $36k+3$ vertices, one in general position and one with a polygonal facet. [Figure 4](edge-budgets.pdf#page=15) shows how local changes reduce the number of paths. The endpoints of the chosen edge stay fixed.

[LaTeX](edge-budgets.tex) · [arXiv source](edge-budgets-arxiv.tar.gz) · [Checks](edge-budgets/)

**[Hamiltonian equators and polygon flips](equator-layers.pdf)** · 37 pages · 6 figures

A cycle through all boundary vertices cuts the surface into two triangulated polygons. A sequence of diagonal changes between the polygons can build a mesh one cell at a time. The order in which we **build** the cells can differ from the order in which we **visit** them. The paper gives an exact test using the sites around each interior edge ([Figure 1](equator-layers.pdf#page=5)). In a family on $14k$ vertices, a Hamiltonian mesh lies exactly $6k$ spatial flips from the nearest mesh obtainable by such a sequence, even when we may choose the boundary cycle.

[LaTeX](equator-layers.tex) · [arXiv source](equator-layers-arxiv.tar.gz) · [Checks](equator/)

### Which faces have to change?

In the [five-vertex example](#why-the-first-and-last-faces-matter), the new diagonal passes through the old face. Look from the apex $p$. The old and new diagonals must cross in the drawing. If they do not cross strictly, call the old face a **blocked wall**. A later change elsewhere can make the wall removable.

**[A spanning polygon of triangles](zipper-cycles.pdf)** · 12 pages · 4 figures

Theorem 6.1 gives a case where all blocked walls can stay. The blocked triangles form a polygon containing every projected vertex and the opening. Strict blocking and the degree condition matter. The two drawings in [Figure 4](zipper-cycles.pdf#page=12) share the same boundary. They show how a cycle can leave one side of the polygon and return through the other.

[LaTeX](zipper-cycles.tex) · [arXiv source](zipper-cycles-arxiv.tar.gz) · [Checks](zipper/)

**[Forced loss of blocked walls](blocked-walls.pdf)** · 17 pages · 4 figures

On one family with $114k+13$ vertices, every successful mesh loses at least $k$ initially blocked walls for two prescribed contacts, or $k-2$ if the ends are free. Both bounds are attained for every $k\ge 2$. [Figure 4](blocked-walls.pdf#page=14) shows the first exchange making the second possible.

[LaTeX](blocked-walls.tex) · [arXiv source](blocked-walls-arxiv.tar.gz) · [Checks](blocked-walls/)

**[Corner intervals and missed faces](corner-intervals.pdf)** · 22 pages · 6 figures

Can we do all the flips at once, with no two using the same input cell? The paper gives an exact test. In a family on $78k+8$ vertices, a single round needs $3k$ flips. By reusing cells as in [Figure 6](corner-intervals.pdf#page=18), two rounds use $2k$ flips in total, which is optimal even with unlimited rounds.

[LaTeX](corner-intervals.tex) · [arXiv source](corner-intervals-arxiv.tar.gz) · [Checks](fan-labels/)

### Can we make a path with two fixed contacts?

**[Blocked triangles](blocked-triangles.pdf)** · 22 pages · 4 figures

A 24-site example allows any single contact but no pair in the initial mesh. Sixteen different single flips each give a mesh that works for all three pairs.

[LaTeX](blocked-triangles.tex) · [arXiv source](blocked-triangles-arxiv.tar.gz) · [Checks](rooted-polygons/)

**[Saturated projections](saturated.pdf)** · 20 pages · 4 figures

Given a coloring with both colors connected, a linear-time test decides whether certain local changes and choices of diagonals complete an insertion.

[LaTeX](saturated.tex) · [arXiv source](saturated-arxiv.tar.gz) · [Checks](saturated-sites/)

**[Prescribed corners](prescribed-corners.pdf)** · 18 pages · 4 figures

On five-connected triangulations one can assign consecutive pairs of triangles at sufficiently separated sites. Lifting this to tetrahedra needs geometric tests.

[LaTeX](prescribed-corners.tex) · [arXiv source](prescribed-corners-arxiv.tar.gz) · [Checks](corner-pairs/)

**[Three-colored disks](colored-stars.pdf)** · 17 pages · 4 figures

Two tests decide whether a colored pentagon can represent all visits through a ring of tetrahedra. A single drawing of an icosahedron shows why the choice of cycle matters.

[LaTeX](colored-stars.tex) · [arXiv source](colored-stars-arxiv.tar.gz) · [Checks](color-patches/)

### Which large families admit a walk?

**[Long strips](long-strips.pdf)** · 18 pages · 6 figures

Two triangular fans sharing a sufficiently long path force a cycle under the stated boundary hypotheses. Polygonal facets elsewhere are allowed.

[LaTeX](long-strips.tex) · [arXiv source](long-strips-arxiv.tar.gz) · [Checks](strip-cycles/)

**[Joining cycles](convex-rings.pdf)** · 13 pages · 4 figures

A tree inside a convex polygon supplies one cycle. Under the visibility, edge and degree hypotheses it can join the cycle outside, even when all direct flips across the polygon fail.

[LaTeX](convex-rings.tex) · [arXiv source](convex-rings-arxiv.tar.gz) · [Checks](ring-exchange/)

**[Three paths on a nonagon](nonagon.pdf)** · 20 pages · 4 figures

The disk result above gives a cycle on the surface and, under the facet conditions, a path through tetrahedra.

[LaTeX](nonagon.tex) · [arXiv source](nonagon-arxiv.tar.gz) · [Checks](nine/)

**[One triangular annulus](one-layer.pdf)** · 17 pages · 4 figures

A count of even gaps gives sharp guarantees for two triangulated polygons joined by a strip, when one polygon is a fan and all gaps are positive.

[LaTeX](one-layer.tex) · [arXiv source](one-layer-arxiv.tar.gz) · [Checks](paired-rims/)

### Why do some natural strategies fail?

**[Two adjacent vertices](two-apices.pdf)** · 15 pages · 4 figures

If every new cell must contain the inserted vertex, every allowed insertion can fail even to give a cover by cycles. Changing two old cells suffices in the examples.

[LaTeX](two-apices.tex) · [arXiv source](two-apices-arxiv.tar.gz) · [Checks](twin-apex/)

**[Angular fans](angular-fans.pdf)** · 18 pages · 5 figures

Prescribing every sector about a segment can force a mesh that needs linearly many paths. The paper gives exact distances to a path and to a cycle under flips.

[LaTeX](angular-fans.tex) · [arXiv source](angular-fans-arxiv.tar.gz) · [Checks](angular/)

**[Repairing two omissions](repair-radius.pdf)** · 23 pages · 4 figures

Two unvisited cells can each be repaired locally on their own. Fixing both can force changes a distance proportional to the size of the entire polytope.

[LaTeX](repair-radius.tex) · [arXiv source](repair-radius-arxiv.tar.gz) · [Checks](radius/)

**[Joining contours](contour-switches.pdf)** · 20 pages · 6 figures

One round of disjoint flips can leave an unbounded number of paths necessary at a specified vertex. Two rounds give a single path, including on examples with quadrilateral facets.

[LaTeX](contour-switches.tex) · [arXiv source](contour-switches-arxiv.tar.gz) · [Checks](contours/)

## What has been checked

All seventy-two papers above are author preprints. Each source contains its bibliography and vector figures. Each arXiv archive contains the standalone source, so no checkout is needed to typeset the paper. The separate checks link to the code and data needed to reproduce the computations. The [four figures in this guide](figures/) have their own source and a small exact test.

Each of these manuscripts was reviewed in a separate Codex context. The programs were run again on copies of the release inputs. Both a clean direct build and a clean build from the unpacked archive produced the same PDF for each paper. The review is internal. The [Lean 4 record](lean/README.md) identifies exactly which statements have formal proofs. The general existence question has no formal proof here.

Nazeeh Abdul-Hadi developed the research framework, chose the problem, directed the investigation and set the standards for exact geometry, verification and publication. OpenAI Codex developed the arguments, code and drafts and carried out the computational and internal review work. Each paper gives its own contribution statement.

## What would settle the problem?

For a positive answer we need a walk in some vertex-only mesh of **every** convex three-polytope, in its given coordinates. For a negative answer we must exclude **all** legal meshes of one explicit polytope, with the ends free. The [eight-vertex seam](gluing/seam.md) shows that even two good walks may fail to join. The same polytope has a walk after a different local change.

### Two open steps in the reduction

**P. Can we prescribe enough connections through a pentagon?** Start with a disk of the triangulated surface opposite a vertex. Each rim side gives a triangular contact by joining it to that vertex. Some smaller four-sided disks may already offer all eight ways of connecting their sides. For the graph test alone, put a temporary center in each of these and a cap joined to the five rim sites. Every three-cycle must be a face. Every chordless four-cycle must surround a lone temporary center on one side. The centers are pairwise nonadjacent and every other degree is at least five. No temporary vertex may be used in a tetrahedron.

For **every** such remaining disk, one needs all ten ways to pair four sides without crossings, plus enough single pairs. Erase any one side from the cyclic order. No two consecutive sides in the shorter cycle may both be unavailable as partners of the erased side. The [exact transfer test](pentagonal-reduction.pdf#page=2) requires a suitable set of at least seventeen requests. A different mesh may serve each. Proving P would settle the simplicial case and the marked triangular insertion theorem.

The [central component theorem](square-forests.pdf#page=16) pinpoints where the argument stops. Cut the polygon formed by sites two steps from the cap along its chords. A smallest failure would leave a central piece whose more distant sites contain a cycle. Its size, depth and internal degrees have no known bounds here. The [coloring method](forest-extensions.pdf#page=3) can already handle some such pieces. Its failure certifies a limit on joining the chosen pieces directly. A flip can change the answer.

**U. Can we find even one passage in the remaining polygonal cases?** At a suitable vertex of a polytope with polygonal facets, the projected rim can have straight corners. In the [unmarked test, Definition 9.2](pentagonal-reduction.pdf#page=18) we need one pair of ends after the four-sided cuts. The only unbounded rim in the curvature list comes from a vertex with three triangular facets and one polygonal facet. The straight corners then lie on one side. The tests for one or two temporary end triangles do not handle an arbitrary chain. Theorem 9.3 proves that P and U together imply existence for all convex three-polytopes.

### Why a local repair test still leaves an existence problem

The [matching theorem](visibility.pdf#page=4) takes the mesh, the visits and their contacts as input. It does not produce the starting paths. Choosing a walk that covers the largest possible volume while moving away from one viewpoint can fail, even with the freedom to choose the viewpoint and mesh. The [second solid](visibility.pdf#page=12) has a forward walk covering less volume that can be completed by one flip, so failure of this rule gives no counterexample to TOPP 29. A proof using these repairs would have to construct the initial visits and establish a matching covering every omission.

### What would justify reopening this route?

A useful step would be a rule that keeps the required pairings across an arbitrary cyclic central piece, a proof that the surrounding walk can always avoid its missing pairings, or a construction that passes a whole straight chain in the original coordinates. A different global construction could bypass both tests. Neither P nor U is known to be necessary for TOPP 29. Further enumerations of small disks alone do not give a bound on the first possible failure.

The [literature record](literature.md) and [verification record](verification.md) distinguish external results, internal proofs, exact computations and the limited scope of the formal checks.
