# Regular liftings miss spanning polygons, even when the affine chart varies

The [Euler sum over convex subdivisions](euler.md) suggests using lower convex hulls of lifted points to aggregate compatible polygons through height space. A regular triangulation is obtained by lifting each point $r$ to a height $h_r$ and projecting the lower faces of their convex hull. A necessary condition for an edge $uv$ to be strictly exposed on the lower hull is an affine function taking exactly the prescribed heights at $u,v$ and strictly smaller values at the other sites. In a triangulation of a point set in general position induced by lower faces, each triangulation edge satisfies this condition: take an interior combination of the planes supporting its adjacent lower facets, or tilt a hull facet plane slightly about its hull edge. Arbitrary refinements of a nontriangular flat lower face need not be regular.

## A cyclic inconsistency with six points

Take $A_0=(0,0), A_1=(6,0), A_2=(0,6)$ and $B_i=(1,1)+A_i/2$. Subscripts on $A,B$ are cyclic modulo three. The polygon $A_0,B_1,A_1,B_2,A_2,B_0$ is simple. It contains all three edges $A_iB_{i+1}$. The geometry is the standard nested-homothetic-triangle obstruction to regular triangulations; the selection of these edges within a spanning polygon is essential here. [Background on regular triangulations and the lifting example, ETH lecture notes](https://ti.inf.ethz.ch/ew/courses/Geo25/lecture/gca25-10.pdf).

In each trapezoid, the point with affine representation $(A_i+2B_{i+1})/3$ is also $(A_{i+1}+2B_i)/3$. Apply the putative lower supporting affine function for $A_i B_{i+1}$ to these two representations. On the first pair it attains both heights; on the second pair it is strictly below both. Consequently
$$
h(A_i)+2h(B_{i+1}) < h(A_{i+1})+2h(B_i).
$$
Summing all three inequalities gives the same sum strictly less than itself. Thus **there is no regular triangulation containing this polygon**. A nonregular triangulation suffices in the Euler identity; omitting all nonregular supports would give this polygon zero contribution.

## An obstruction that survives every change of chart

Even allowing a different line at infinity for each regular support does not guarantee coverage of every *labeled cycle*. Here chart changes may redraw an edge as the complementary projective arc when its endpoints switch relative signs. Use the following three affine copies of the six points, listed in the order $A_0,A_1,A_2,B_0,B_1,B_2$, and two further points.
```text
(0,0), (222,180), (432,-6), (109,29), (220,119), (325,26)
(10000,5000), (10120,5114), (10420,5054), (10090,5028), (10150,5085), (10300,5055)
(20000,0), (20204,150), (20486,-54), (20115,16), (20217,91), (20358,-11)
(22001,-5000), (-2003,-4801)
```

In each copy follow $A_0,B_1,A_1,B_2,B_0,A_2$. Concatenate these three paths left to right, append the last two points, and close to the start. The verifier checks general position and simplicity by exact determinants. This polygon again contains all three marked diagonals of every copy.

Take any nonsingular projective map sending every input vertex to a finite point, and let $d(x,y)$ be its affine-linear denominator. If nonconstant, the line $d=0$ misses the convex hull of at least one copy. Indeed the left and right copies lie in the horizontal band $[-54,180]$ in height, and their x-ranges lie strictly on either side of the middle copy's x-range. Any line meeting both their hulls is nonvertical and stays within that height band throughout the middle x-range. The middle hull is above height 4999. A constant denominator likewise has one sign throughout every copy.

On an uncut copy normalize the entire projective matrix so its denominator is positive there. If heights $h'_r$ strictly exposed the three marked edges in the transformed input, restrict their supporting planes to the six points and pull them back. The original height at $r$ is $d(r)h'_r$. If $\ell'$ is a transformed affine plane function and $T$ the chart map, then $d(r)\ell'(T(r))$ is affine in $r$. Positive multiplication preserves each strict supporting inequality and contact equality on this copy. This would strictly expose all its marked edges in the original coordinates, contradicting the six-point proof. Thus no chart admits a regular triangulation covering the indicated cycle, regardless of whether it remains simple in that chart.

This rules out a term-by-term enumeration that requires every polygon to occur in at least one regular support in some chart. The argument gives neither a lower bound on arbitrary counting algorithms nor an obstruction to numerical identities that do not preserve individual cycles.

## Chart changes and the earlier hull parameter

For the six-point set, the hull has at most five vertices in every chart. For an infinity-line sign vector $s$, pair $ij$ is on the transformed hull exactly when $s_k\operatorname{orient}(p_i,p_j,p_k)$ has constant sign over $k\ne i,j$. This follows from the determinant rule for projective reorientation. Even testing all sign vectors up to overall negation, including unrealizable ones, gives at most five such pairs; the verifier enumerates all 32 vectors.

Arbitrarily many disjoint affine copies can be placed in general position by generic rational translations and affine changes. For instance, place the copies successively: choose a rational linear part avoiding parallelism of any of its finitely many pair directions to those of earlier copies, then choose a rational translation off the finitely many lines creating any collinear triple across copies. In any chart, at least one point per copy is strictly interior to its own transformed hull and hence interior to the whole set. With $n=6k$ this leaves at least $k$ interior points in every chart. No chart can make the near-hull parameter uniformly small on this family. General position also leaves the line-deletion parameter at $n-2$.

Lean 4 checks the six-point affine-plane contradiction for integer heights and plane coefficients. Clearing denominators covers rational certificates. The written proof above applies directly to real heights and includes the chart argument. [Formalization](lean/RegularSupport.lean).

Run `python3 -B verify_regular.py` for the affine dependencies, both polygons, disjoint height bands and hull-sign enumeration.
