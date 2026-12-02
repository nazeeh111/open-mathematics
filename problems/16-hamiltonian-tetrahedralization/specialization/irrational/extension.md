# A Hamiltonian extension of every planar point configuration

**Theorem.** Let $S$ be any labeled set of $n$ distinct, affinely spanning points in the real plane. There is a simplicial convex 3-polytope inscribed in the unit sphere with $4n+3$ vertices, including a vertex $N$ and $n$ marked vertices. Central projection of the marked vertices from $N$ to a plane recovers $S$ up to an invertible affine map. The polytope has a vertex-only tetrahedralization with a Hamiltonian path through $6n$ tetrahedra, every one incident to $N$. If the coordinates of $S$ belong to a subfield $K$ of the reals, the output vertices can be taken in $K^3$.

In particular, arbitrary planar collinearities and planar realization-field obstructions can occur in a Hamiltonian inscribed 3-polytope. For Perles' planar configuration this gives a positive example whose full labeled order type requires irrational coordinates. A rational realization of that order type would yield a rational realization of the planar projective incidences by projecting the marked labels from the rational apex. This conclusion concerns the order type, which includes coplanarities in planes that cross the interior of the hull. The same face lattice can have other realizations. [Perles fixture and transfer](README.md)

## Placing the columns

Apply a shear $(x,y)\mapsto(x+sy,y)$ with nonnegative integer $s$ so that the original points have distinct first coordinates. Each pair forbids at most one shear, so trying $0$ through $\binom n2$ suffices. Translate and scale the coordinate axes independently so that the first coordinates $x_1<\cdots<x_n$ range from zero to one, and the second coordinates range from zero to one. Number the original points in this order, beginning at one.

At $x_i$, let $U_i=8-x_i^2/10$ and $L_i=-U_i$. Place a guard point at each of those two heights. In odd columns place one further guard at $L_i+1$. In even columns place it at $U_i-1$. Retain the original point as the fourth point in each column. Add two end points at $(-1,0)$ and $(2,0)$, called columns zero and $n+1$. The upper and lower guards form strictly concave and strictly convex chains. The slopes to the two end points are steeper in absolute value than the slopes of the interior chains. Thus the planar hull visits the two end points and all outermost guards in order, with exactly two points on every supporting edge line.

For a small positive dyadic $e$, put $t=e^2$ and move every planar point by
\[
 (x,y)\longmapsto (x+t e y,e y).
\]
This invertible affine change preserves the marked planar order type. It makes all columns parallel to $D=(t,1)$, and leaves the hull incidences unchanged. Write $h(p)=D\cdot p$ for a moved point.

## Each strip contributes one path

Consider two adjacent columns. Order the consecutive pairs in each column from bottom to top. Their midpoints in the $h$ coordinate are strictly increasing. Merge the two sorted lists of midpoints. Start with the bottom point in each column. Each merge step advances one column by one point, producing the triangle on the old joining segment and the new one. A one-point end column contributes no midpoint. The joining segments progress from bottom to top without crossing. They partition the strip into triangles in a single shared-edge path. All strips together triangulate the planar hull.

For sufficiently small $e$ there are no equal midpoints between two columns. Before division by two, the height of a consecutive pair in column $i$ is $2t x_i+(1+t^2)e(y+y')$. For pairs in different columns, different original average heights thus have the same strict relative order for sufficiently small $e$. When the averages agree exactly, $t(x_i-x_j)\ne0$ breaks the tie.

Each triangle in this merge has a strictly empty circumcircle. To see this first within the strip, take the step that uses a pair in one column and a current point in the other. Its circumcenter $c$ satisfies $D\cdot c$ equal to the midpoint height of the pair. Within a line parallel to $D$, nearest points to $c$ change exactly at those midpoint heights. Thus the pair and the current point are the only nearest points within their respective columns, with the same distance by the defining circumcircle. All other points in the two columns lie strictly outside. For the end columns the nearest point is unique throughout.

No other column can intrude for all sufficiently small $e$. For any candidate triple using a consecutive pair in column $i$ and a point in column $j=i\pm1$, the pair bisector has equation $t c_x+c_y=O(e)$. The bisector of a pair across the columns has normal tending to $(x_j-x_i,0)$ and limiting equation $c_x=(x_i+x_j)/2$. The two linear equations have independent limiting normals. Their unique solution tends to $((x_i+x_j)/2,0)$, and its circle tends to the circle of diameter $[x_i,x_j]$ on the horizontal axis. Every remaining column has its abscissa strictly outside this interval. There are finitely many triples and points. One sufficiently small dyadic choice achieves all the strict inequalities.

For sufficiently small $e$, the uppermost pair midpoint of an even column exceeds those in neighboring odd columns, since its original height is $U_i-1/2>7$, whereas the odd average of the old height and $U_j$ is at most $9/2$. The lowermost pair midpoint of an odd column is less than those of neighboring even columns by the corresponding lower-guard bound. Consequently the two strips incident with an even column both have their top terminal triangle on its uppermost segment. At an odd column they both have their bottom terminal triangle on its lowermost segment. In the end strips the same terminals are provided by the one-point fan. Traverse strip zero from top to bottom, strip one from bottom to top and continue alternating. Consecutive strips join at a full edge. The triangle order spans the entire planar triangulation.

## Lifting to the sphere

For each moved point $(x,y)$, set $r=x^2+y^2$ and take
\[
 \left(\frac{2x}{1+r},\frac{2y}{1+r},\frac{r-1}{1+r}\right).
\]
Add $N=(0,0,1)$. All the points are distinct and extreme since the tangent plane to the unit sphere exposes each one. The central projection $(X,Y,Z)\mapsto(X/(1-Z),Y/(1-Z))$ recovers the input planar coordinates after the stated affine changes.

An empty-circle equation $x^2+y^2-ax-by-c=0$ becomes the plane equation $1+Z-aX-bY-c(1-Z)=0$. Its value at $N$ is two. All other lifted points are on its strict positive side, so each strip triangle lifts to a triangular hull facet. Each supporting hull edge in the plane gives a triangular facet through $N$, by homogenizing its supporting line equation. There are $2n+2$ such edges. There are $6n$ strip triangles, because each of the $n$ four-point columns contributes its three consecutive pairs to both incident strips. These $8n+2$ distinct triangular facets exhaust the hull, since a convex polyhedron with $4n+3$ vertices has at most $2(4n+3)-4$ facets.

Cone every facet avoiding $N$ from $N$. A ray through a hull interior point reaches a unique last boundary point on such a facet, and each positive-dimensional overlap of cones is the cone on the corresponding intersection of boundary faces. Thus this is a face-to-face tetrahedralization. Each consecutive pair of planar strip triangles shares a full edge, so their cone tetrahedra share a full triangle in the same order. All construction parameters use field operations and rational constants, including the choice of a sufficiently small dyadic $e$.

## Exact replay

Run these commands in this directory:

```sh
python3 strip_extension.py
python3 strip_extension.py --perles
```

The first run starts with seven rational points containing collinear triples and produces a 42-tetrahedron path on 31 vertices at $e=1/32$. The second uses nine points over the golden-ratio field and produces a 54-tetrahedron path on 39 vertices at $e=1/64$. The [constructor](strip_extension.py) checks strict planar hull supports, every empty circumcircle against every other label, all consecutive shared edges, all sphere equations, the recovered orientation of every marked triple, distinct cells, and the facet count. Supply `--points` with a JSON list of integer or quoted rational pairs to use another input. The optional `--save` writes the algebraic-coordinate data and tetrahedra in path order. The geometric extension theorem is a written proof.

Nazeeh Abdul-Hadi specified the unrestricted existence question and the all-mesh standard for a counterexample. OpenAI Codex developed the extension and implemented the exact construction. This extension adds original hull vertices to build a different polytope, so the unrestricted question for a specified initial 3-polytope remains open.
