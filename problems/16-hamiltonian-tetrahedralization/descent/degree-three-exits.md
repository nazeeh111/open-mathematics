# A forced flip at a prescribed vertex of a pulling mesh

Let a simplicial convex 3-polytope have a vertex $k$ whose neighbors, in cyclic order, are $r_0,\ldots,r_{d-1}$. Write $F_i=k r_i r_{i+1}$ and let $G_i=x_i r_i r_{i+1}$ be the other hull facet on its rim edge. Indices are cyclic. A pull from a vertex $z\ne k$ means the tetrahedra obtained by coning $z$ to every hull triangle missing it.

**Strict exit.** Suppose every rim vertex has hull degree at least five. From the pull at any $z$ for which some $G_i$ misses $z$, there is a strict $2\to3$ flip across $zr_ir_{i+1}$ inserting the edge $kx_i$. The same conclusion holds if each $G_i$ is different from its two cyclic neighbors and its third vertex $x_i$ lies on neither neighboring facet. In particular, for a degree-three $k$ it suffices that the three opposite tips be distinct and outside the triangle of neighbors. This allows arbitrary coplanar quadruples elsewhere. The [stacked octahedral disk](../factors/octahedral-port-flip.md) uses precisely this case.

**Aligned exit.** If the rim vertices have degree at least four, the same assertion holds allowing one additional operation, a simultaneous diagonal change in the two pyramids over a flat convex quadrilateral ($4\leftrightarrow4$). In general position only the ordinary forward flip occurs. None of the assertions requires coplanarity of the rim.

## Selecting the face

Take $k$ as origin. Normalize the supporting plane of $G_i$ to $L_i=1$ with $L_i$ linear and $L_i\le1$ on the hull. This is possible since $G_i$ misses $k$. Choose $i$ minimizing $L_i(z)$, so $L_i(z)<1$. Put $r=r_i,s=r_{i+1},x=x_i,L=L_i,P=L_{i-1},N=L_{i+1}$. The apex $z$ misses $G_i$, hence differs from $r,s,x$ and misses $F_i$ as well. Since $krs$ is a true triangular supporting facet, $x,z$ are strictly on the same side of its plane. Thus $z,r,s$ are a basis and
$$
x=t z+u r+v s,\qquad t>0 .
$$
The sign of $t$ follows by applying a supporting linear form vanishing on $krs$. The two differences of outer supports give
$$
 v(1-P(s))=1-P(x)+t(P(z)-L(z)),\qquad
 u(1-N(r))=1-N(x)+t(N(z)-L(z)).
$$
Both right sides are nonnegative. Moreover $P(s)<1$ and $N(r)<1$: if $G_{i-1}$ contained $s$, its triangle would be $r_{i-1}rs$ and equal $G_i$. This closes the hull link of $r$ with just three neighbors. The degree-four hypothesis rules this out, and similarly at $s$. Thus $u,v\ge0$. They cannot both vanish since no three distinct extreme points are collinear.

If $x$ lies on neither neighboring facet, both coefficients are positive. This is automatic at rim degrees at least five. In fact $x\in G_{i-1}$ requires $x=r_{i-1}$, which gives the excluded triangular ear, or $x=x_{i-1}$. In the latter case the four hull triangles $kr_{i-1}r,krs,xsr,xrr_{i-1}$ close the link of $r$, giving it degree four. The other end is symmetric.

Applying $L$ gives $1=tL(z)+u+v<t+u+v$. Dividing the displayed vector equation by $t+u+v$ now exhibits an interior point of segment $kx$ strictly inside triangle $zrs$ whenever $u,v>0$. The two cone cells over $F_i,G_i$ fill the convex triangular bipyramid of this strict circuit. Replacing them by its three tetrahedra around $kx$ gives the asserted flip.

Suppose instead $v=0$. Then $u>0$, $P(z)=L(z)$ and $x=x_{i-1}$. The two segments $kx$ and $zr$ meet in both relative interiors, so their four extreme endpoints form a planar convex quadrilateral with those diagonals. The four hull neighbors of $r$ are $k,s,x,r_{i-1}$. None is $z$, since both $P(z)$ and $L(z)$ are less than one. In the pull the four tetrahedra around $zr$ form two pyramids over this quadrilateral, with apices $s$ and $r_{i-1}$ on opposite sides. Indeed each pyramid consists of the two old tetrahedra over its two base triangles along $zr$; the two pyramids have disjoint interiors in the initial mesh. Changing the base diagonal in both pyramids gives the four-cell switch. The case $u=0$ exchanges $r,s$. The regular octahedron, pulled at one equatorial vertex with $k$ at a pole, requires this switch to insert the pole-to-pole edge. [Integer replay](supporting-exits.py)

## Consequences for full meshes

* On every simplicial hull of minimum degree five, every pulling mesh has at least $\lceil(n-1)/2\rceil$ distinct strict forward flips. Fix $z$. For each $k\ne z$ there is a $G_i$ missing $z$. If $z$ is off the rim, otherwise all $x_i=z$, forcing a degree-four rim vertex. If $z$ is on the rim and every $G_i$ contains it, the first rim edge after its immediate neighbor has third vertex $z$, forcing a triangular ear. Different target vertices $k$ can account for the same flip only at the two ends of its new edge.
* There is a batch of pairwise independent strict flips whose inserted edges together meet at least $\lceil(n-1)/3\rceil$ vertices. Four-color the planar hull graph, using the four elements of the group of order four of exponent two. Give each candidate the sum of the colors at the two ends of its base edge $r_i r_{i+1}$. The three sides of any triangular facet have three different nonzero sums. Within a color class the chosen flips therefore remove disjoint sets of old cells and preserve the boundary of each replacement. They can be performed simultaneously. Across the three classes the sets of inserted-edge endpoints cover all vertices except possibly $z$, giving the count. This is an application of the [Four Color Theorem](https://doi.org/10.1006/jctb.1997.1750).
* Suppose for each candidate minimizing row in the strict case that deleting the single cell $zG_i$ from the cone leaves a spanning path. Choose a strict row. Insert the three-cell clique of the flip in place of $zF_i$ on its path. Distinct path contacts of that host lie on distinct new cells, and every other cell survives. This yields an unrestricted Hamiltonian tetrahedralization. Existence of the requisite punctured paths is still an additional hypothesis.

The [Lean support comparison](../lean/geometry/SupportingExit.lean) derives a strict segment–triangle crossing from the two neighboring supports and a span hypothesis. Its local theorem applies at the selected minimizing row even if $z$ is itself on the rim elsewhere. The [three-coordinate proof](../lean/geometry/MaximumCornerCrossing.lean) gives a separate elementary maximization in the degree-three case. The identification of hull incidences, the aligned four-cell operation and simultaneous-flip count are written proofs. Nazeeh Abdul-Hadi specified the unrestricted vertex-only problem and the requirement to test all tetrahedralizations for any counterexample. OpenAI Codex derived the comparison and implemented the checks.
