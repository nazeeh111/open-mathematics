# Walking through a convex polytope

[The question](https://topp.openproblem.net/p29) · [Proofs and examples](#which-paper-should-i-read) · [Verification](#what-has-been-checked) · [All project results](README.md)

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

All twenty-three papers above are author preprints. Each source contains its bibliography and vector figures. Each arXiv archive contains the standalone source, so no checkout is needed to typeset the paper. The separate checks link to the code and data needed to reproduce the computations. The [three figures in this guide](figures/) have their own source and a small exact test.

Each of these manuscripts was reviewed in a separate Codex context. The programs were run again on copies of the release inputs. Both a clean direct build and a clean build from the unpacked archive produced the same PDF for each paper. The review is internal. The [Lean 4 record](lean/README.md) identifies exactly which statements have formal proofs. The general existence question has no formal proof here.

Nazeeh Abdul-Hadi developed the research framework, chose the problem, directed the investigation and set the standards for exact geometry, verification and publication. OpenAI Codex developed the arguments, code and drafts and carried out the computational and internal review work. Each paper gives its own contribution statement.

## What would settle the problem?

A proof must produce a suitable mesh for **every** convex three-polytope in its given coordinates, or prove one exists. A counterexample must exclude **every** admissible mesh of one explicit polytope. Fixing a vertex, insisting that particular faces survive, or bounding how far the mesh may change adds conditions. Failure under any of these restrictions leaves the original question open.

The main difficulty for insertion is to make the two required contacts work in an arbitrary piece. A local change that repairs one missed tetrahedron can consume a tetrahedron needed for another repair. The alternatives must fit together geometrically and leave a single path. The [literature record](literature.md) separates this question from results that allow extra vertices.
