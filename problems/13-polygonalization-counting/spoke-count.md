# Counting noncrossing assignments to hull sites

The weighted assignment count extracted by [simultaneous hull-chain interpolation](diagonal.md) is computable in polynomial time even with an unbounded number of sites. The algorithm also permits an arbitrary list of allowed sites for each interior point.

Let $I$ be $q$ strictly interior points of a rational point set in general position, and let $V$ be a set of exposed hull vertices. An allowed pair $(v,p)$, with $v\in V$ and $p\in I$, represents the segment $vp$. An assignment chooses one allowed segment per interior point, without proper crossings. For integer weights $w_i$ on sites $v_i$, the quantity of interest is
$$
B(\mathbf w)=
\sum_{f\ \mathrm{admissible}}
\frac{q!}{\prod_i d_i(f)!}\prod_i w_i^{d_i(f)},
$$
where $d_i(f)$ is the number assigned to $v_i$. The method also computes the unweighted count, by replacing the occupancy weight for each site with one.

## Encode allowed pairs as optional triangular notches

Construct a strictly convex polygon $P$. Each allowed pair has a distinct boundary edge of $P$ as its base and a distinct tip strictly inside $P$. These form a triangular notch. Both endpoints of every notch base are mandatory. Selecting the notch inserts its tip between its base endpoints in the counterclockwise boundary list. Separating base edges by intervening hull edges keeps all bases vertex-disjoint. The notch interiors intersect exactly when the two pairs have the same interior point or their original spokes cross. In all other cases the closed notches are disjoint.

The following sequence constructs the geometry with rational coordinates.

1. First extend each allowed spoke a short positive distance beyond its point $p$, keeping its new tip strictly inside the original hull. Two distinct spokes to the same $p$ now cross properly at $p$ because they approached from different nonparallel directions. Spokes from distinct sites to distinct points retain their original crossings and disjointness when the extension is small enough.
2. At each site move the grounded endpoints to distinct locations on a short supporting line through the site. Order the locations by the ratio of tangential to inward coordinates of their tips, measured from the site. This makes the spokes from the same site disjoint. More explicitly, at height zero the ground endpoints are in that order. At the smaller of any two tip heights the order is still that of the original rays when the moves are small enough. The difference of the two horizontal coordinates is affine between these heights. Crossings and disjointness for pairs from distinct sites are preserved by small moves.
3. Give each grounded endpoint two nearby points on its supporting line, one on each side, to form the notch base, and use the extended tip as the third point. The base intervals are disjoint. Each median retains the original proper-crossing relationships, and a median's relative interior lies in the triangle's interior. Thus proper crossings give positive-area overlaps. For disjoint medians a sufficiently thin triangle on each median preserves disjointness. The hull vertices and unused hull edges separate the groups of bases for different sites.
4. Bend the bases at each selected site slightly inward by a positive multiple of the squared tangent coordinate, along the inward normal. This makes each row strictly convex when traversed counterclockwise. Every originally supporting edge between different sites remains strictly supporting. Consecutive edges of a row are supporting after the bend because all off-row points stay strictly on the inward side and all other row points lie strictly above its consecutive secant. Crossings of medians and disjointness of compatible triangles are stable under the bend. Finally make a further generic perturbation preserving these strict properties so that no three candidate vertices are collinear and no four cocircular.

All the small steps can use polynomial bit length. At each step a rational configuration with strict determinant inequalities has rational lower bounds of polynomial bit length on the magnitudes of its nonzero predicates. Disjoint compact rational segments or triangles have a positive minimum separation with a squared rational value of polynomial bit length, as it is attained on a vertex and an opposing edge or vertex. In step 2 the same-site order uses nonzero slope differences from the original sites. In step 4 the strict turn for every triple in one row follows explicitly from the quadratic displacement with the tangent parameters increasing. One can therefore use a sufficiently small dyadic perturbation at each step, by checking the strict properties and halving. For the final generic perturbation, move the points one at a time in small rational boxes chosen to preserve all strict properties. Avoid lines through two already placed vertices and circles through three. Choose a horizontal grid row avoiding all horizontal forbidden lines, then a grid position avoiding the other lines and circles, each of which meets the row at most twice. A polynomial number of grid positions suffices. The number of stages with a distinct geometric scale is constant, and the final boxes may use the same precision bound from the rational configuration preceding the generic perturbation.

Choose the seam of the cyclic boundary list at a non-notch hull edge between groups, so that the endpoints of the list are mandatory and the optional tips at each site occupy one contiguous group in the tip subsequence. The length $N$ of the full list, including every potential tip and all mandatory hull vertices, is polynomial in the input length.

## A parse with positive triangles recognizes feasible selections

An abstract triangulation of a selected subsequence is an ordinary triangulation of an abstract polygon whose vertices occur in precisely that order. Map the triangles to the actual plane, maintaining their counterclockwise orientation in the abstract polygon. Every selected notch substitutes the two sides of a triangle for its hull base. For any point $x$ avoiding the finitely many mapped edges, the winding number of the mapped boundary is therefore
$$
\mathbf{1}_{P}(x)-
\sum_{\text{selected notches }T}\mathbf{1}_{T}(x).
$$
It is also the sum of the winding numbers of all mapped triangle boundaries, since each abstract internal edge occurs twice with opposite orientation.

If every triangle has positive orientation, this sum is nonnegative. Thus two selected notch interiors cannot overlap: a point in the overlap, away from edges, would give a negative winding number. Conversely if no selected notches overlap, they are pairwise disjoint as closed sets by the construction, and hence their boundary substitutions form a simple polygon admitting a triangulation. This proves feasibility of a selection exactly when a positive-triangle parse exists.

For a feasible selection the same identity proves that any positive-triangle parse is a geometric triangulation. Its triangle interiors cannot overlap because their sum of winding numbers would then exceed one. They fill the selected polygon because its winding number is one throughout its interior away from the edges and zero outside. All mapped vertices are distinct with no three collinear. Consequently two triangles meet only along a shared whole edge or at a shared vertex when they meet at all. A proper crossing of their edges or another partial contact would violate disjointness of interiors or the general-position condition.

## Count each feasible selection once

Use the unique constrained Delaunay triangulation of each feasible polygon. Its boundary edges are the constraints. The constrained Delaunay characterization for a triangulation requires every nonconstraint edge to be locally Delaunay, and no four cocircular vertices ensures uniqueness. For a convex quadrilateral formed by the two triangles across a nonconstraint edge, the local test is the usual incircle test. A nonflippable edge between triangles whose union is nonconvex is locally Delaunay automatically. [Shewchuk, *Lecture Notes on Delaunay Mesh Generation*, Theorems 13 and 17](https://people.eecs.berkeley.edu/~jrs/meshpapers/delnotes.pdf).

Use interval states $(i,j,u)$, where $i<j$ are selected vertices of the full ordered list and $u$ is the third vertex of the parent triangle across chord $ij$. At the seam there is no parent. The state constructs the subchain strictly between $i$ and $j$.

- A leaf uses $ij$ as a boundary edge and is possible exactly when no mandatory index lies strictly between $i$ and $j$. It chooses no further tips and uses no incircle test.
- An internal state chooses a third index $k$ with $i<k<j$, requires positive orientation of $(i,k,j)$, and when $u$ is present checks the local Delaunay predicate for the two triangles across $ij$. It joins the states $(i,k,j)$ and $(k,j,i)$. The split vertex contributes one selected notch exactly when $k$ is an optional tip.

Every internal edge is checked in the child with a parent witness. Each selected subsequence includes all mandatory vertices because a leaf cannot skip any of them. The recursion is the unique rooted decomposition of each abstract triangulation, so a feasible selection contributes exactly once by the constrained Delaunay property. The winding-number argument excludes any parse of an infeasible selection.

Record the number of selected tips in the open interval, up to $q$, and take the coefficient of cardinality $q$ at the root. Conflicts between tips for the same interior point ensure that a size-$q$ selection is precisely a full assignment.

## Account for site occupancies

The two subchains of a split are disjoint as open intervals, and their only omitted vertex in the parent open interval is $k$. Thus selected tips are counted exactly once by adding the possible contribution of $k$ during the split. For each site, the optional tip indices form a contiguous group in the ordered tip subsequence. An open interval has at most two partially included site groups, where a group is partial if it has a tip index both inside and outside the interval. The other included groups are complete.

Besides cardinality, record a selected-tip count for each partial group. Include the factor $w_i^{d_i}/d_i!$ for a group first completed at this interval, meaning it is complete in the parent interval and incomplete or absent in both child intervals. There is at most one such group at a split because its tip indices lie on both sides of $k$ or include $k$. Its occupancy is the sum of the relevant partial child counts and the contribution at $k$. Groups already complete in a child have already received their factor. At a leaf all occupancies are zero. At the root all groups are complete, so multiply its degree-$q$ answer by $q!$.

There are $O(N^3)$ interval geometries, $O(N)$ third vertices per recurrence, and at most $(q+1)^3$ cardinality and partial-occupancy choices per geometry. Joining the child tables and performing the tests take polynomial time. Integer site weights can be signed and encoded in binary. Rational arithmetic remains polynomial in bit complexity: all denominators divide $(q!)^{|V|}$, and there are at most exponentially many abstract parses in the full list length. Products of weights have degree at most $q$ in the truncated tables.

## Verification and implication

Run `python3 -B verify_spoke_dp.py` in this directory. The test constructs rational notches and checks their pairwise conflict predicates, convex hull, and general position. It compares the complete cardinality table through degree $q$ with direct enumeration of partial assignments. The fixtures include up to four sites, allowed-site lists, and signed weights. The first two leading values multiplied by $2!$ agree with the corresponding hull-chain differences, $4$ and $13$.

This establishes a polynomial algorithm for the leading spoke-assignment family and closes that particular hardness route. It gives no algorithm for lower coefficients of the hull-chain expansion or for unrestricted polygonalization counting.

### Why listing candidate pockets does not extend the algorithm to TOPP 16

For an unrestricted polygon, the path between consecutive original hull vertices can contain an arbitrary sequence of interior vertices. Even for one hull side and a fixed set of interior vertices, there can be exponentially many feasible orders.

For $k\ge 1$ take a triangle with base endpoints $a=(-1,0)$ and $b=(6k+1,0)$ and top $(1/2,10(6k+3))$. Put $k$ four-point blocks inside it. Block $i$, for $0\le i<k$, consists of the translates by $(6i,0)$ of
$$
L=(0,1),\quad U=(1,4),\quad V=(2,2),\quad R=(4,1).
$$
Both paths $L,U,V,R$ and $L,V,U,R$ are simple: $V$ is strictly inside triangle $LUR$, so no disjoint pair of edges among the four points crosses. Traverse one path per block from left to right, joining successive blocks across their disjoint horizontal gaps. Connect the first and last ends to $a,b$. These connections have x-projections disjoint from the interiors of all block strips. The resulting path is interior to the triangle except at its ends, and joining it to the other two hull sides yields a simple polygon. This gives $2^k$ distinct polygonalizations on the same $4k+3$ points, all using just one nontrivial pocket at the same base. All choices survive a common sufficiently small rational general-position perturbation, since nonincident edges in each of the finitely many polygons are disjoint compact segments and incident edges have no backtracking. Thus tabulating a separate candidate for every path would make the optional-notch algorithm exponential. A general algorithm using this approach would need to process these paths implicitly.
