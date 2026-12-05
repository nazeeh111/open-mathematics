# From a boundary path cover to a pulling path cover

Let H be the true facet-adjacency graph of a convex 3-polytope P on n vertices. Start with p disjoint paths covering H, counting singletons as paths with two endpoint slots. Mark a primal edge unused if its dual edge does not occur in the cover. The graph U of unused primal edges on all n vertices is connected and has cycle rank p−1. Indeed one can extend the dual path forest to a spanning tree. Its primal complement is a spanning tree by plane duality, and restoring p−1 primal edges gives U.

At a vertex v, let e(v) count the endpoint slots belonging to facets containing v. Deleting the incident facets from the supplied orders leaves exactly
$$
q(v)=p+\deg_U(v)-e(v)
$$
nonempty intervals. The incidences round v are cyclic, and the used dual edges within them correspond precisely to the used primal edges at v: the intersection of two incident facets that share an edge must be an edge at v. Thus the number of nonempty incident runs is the number of incident facets minus the number of these used edges, namely the unused degree. In a binary word the number of unmarked runs equals one plus the number of marked runs minus the number of marked endpoints, also for a singleton. Sum this identity over the p paths. Each surviving interval yields a path of tetrahedra in a single vertex cone at v: triangulate its polygonal facets with the specified entry and exit sides and concatenate. [Polygon traversal lemma](../facet-path.md)

The sum of the unused degrees is 2n+2p−4. The sum of all e(v) is the sum of the numbers of corners of the 2p endpoint facets, counted with multiplicity, hence at least 6p. In particular
$$
\sum_v q(v)\le n(p+2)-4(p+1).
$$
Each q(v) is positive since some facet misses v. Every v contributing less than p+2 can account for at most p+1 units of the deficit, so at least four distinct apices give at most p+1 intervals. If every cone requires at least p+1 paths, then every such apex saves exactly one unit and at least 4(p+1) attain that bound.

**Sharp comparison on simplicial hulls.** Write b for the minimum boundary path-cover number and c for the minimum over the duals of all vertex cones. Then
$$
 b-1\le c\le b+1 .
$$
For the lower bound, the base facets of an optimal cone cover all boundary facets except the cyclic star of its apex. Opening that cycle into one additional path gives a boundary cover. The upper bound just proved also holds on polygonal hulls. In the other direction a triangle path in a triangulated large facet may visit the facet more than once, so the simplicial argument uses the actual facet structure. The [construction with nonterminal facets](corner-gap.md) attains c=b+1 even after optimizing all orders and all apices, for each b≥1. The opposite inequality is attained already at b=2 by the [58-vertex three-disk hull](stacked-round-barrier.md): its boundary is nontraceable but a pulling cone is traceable, so the lower bound forces b=2.

**A reverse estimate for polygonal facets.** Fix any vertex cone at $v$, allowing an independent triangulation of each true facet missing $v$. Suppose its tetrahedra admit a cover by $k$ disjoint paths. For each true facet $F$ missing $v$, let $a(F)$ be the number of its sides whose other incident true facet also misses $v$. Then the true boundary has a path cover of size at most
$$
 k+1+\sum_{F\not\ni v}\max\{0,\lfloor a(F)/2\rfloor-1\}.
$$
To see this, group cone cells by the true facet containing their base triangle. In each path record the maximal consecutive visits to each group. An internal visit uses two distinct contacts with other groups. Every side counted by $a(F)$ carries exactly one potential such contact, so at most $\lfloor a(F)/2\rfloor$ visits to $F$ can be internal. Keep one internal visit if it exists, and otherwise keep any one visit. Erase every other visit, splitting a path at each erased internal visit and trimming erased ends. Only an internal erasure can increase the count, and it increases it by at most one. This also holds when several consecutive visits of different groups are erased. Contract each retained visit to its facet. The resulting disjoint paths cover all true facets missing $v$, with every retained transition across a true side. Open the cyclic star of $v$ into one more path. In particular, if every true facet missing the apex has at most three sides adjacent to others missing the apex, the simplicial reverse bound still holds at that apex, regardless of the sizes of its facets.

An even $m$-gonal right prism realizes the full erasure cost for a supplied cover. Cone from top vertex 0 and fan the bottom polygon from bottom vertex 0. Its $m-2$ fan triangles each contact a different surviving side quadrilateral. Pair consecutive triangles and extend each pair through both cells over the quadrilateral at either end. All $(m-2)/2$ paths visit the bottom facet internally, so projection splits all but one. The [prism checker](polygon-cover-projection.py) reconstructs these orders and verifies exact coverage and contacts. This measures the cost for the supplied routes. The prism also has other boundary covers.

**When a boundary path suffices.** For p=1, U is a tree. A leaf on an endpoint facet, or an unused-degree-two vertex on both endpoint facets, gives a Hamiltonian cone immediately. More generally, the endpoint facet sizes alone suffice when their sum is at least n−1: the exact sum of q(v) is then at most 2n−1. A simplicial leaf v whose parent w has primal degree at most four also suffices. If the star of v is an internal interval in the supplied order, its end facets are vwa and vwb, and their predecessor and successor lie across wa and wb. With degree three at w these would coincide, impossible; with degree four they are distinct facets sharing the side toward the fourth neighbor of w, giving the required bypass. [Local bypass proof](../descent/punctured-bypass.md) The obstruction at b=1 shows that the existence of the boundary path alone cannot guarantee a Hamiltonian cone.

The [checker](corner-cover.py) verifies all 2,048 cuts of an explicit Hamiltonian order on a hexagonal bipyramid and all 32 cuts of a cube order. The eight-vertex bipyramid order leaves precisely two intervals everywhere, although changing that order does permit a Hamiltonian cone. The [Lean run-count and averaging lemmas](../lean/CornerPathCover.lean) prove the sequence and incidence assertions with the Euler totals supplied in the written argument.

Nazeeh Abdul-Hadi specified the unrestricted vertex-only objective. OpenAI Codex derived the run count, checked its scope, and tested which implications pass to all pulling apices.
