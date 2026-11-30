# Faces of the expansion polyhedron

Let $P$ be a planar point set in general position and $H$ its convex hull edges. A geometric graph is pointed if at each vertex the incident rays lie in an open half-plane. The expansion construction of Rote, Santos and Streinu gives a simple polyhedron of dimension $2n-3$. Its nonempty faces correspond, in reverse inclusion order, to pointed noncrossing edge sets $G$. The face $F_G$ has dimension $2n-3-|G|$. Its unique maximal bounded face is $F_H$, the pointed pseudotriangulation polytope. The vertices of $F_H$ correspond to pointed pseudotriangulations, and its nonempty faces correspond to the pointed noncrossing edge sets containing $H$. The construction uses polynomially many inequalities of polynomial bit size for rational input. [Rote, Santos and Streinu, Theorems 3.1 and 3.9](https://arxiv.org/abs/math/0206027).

## What the faces encode

Every geometric Hamilton cycle $C$ is pointed in general position because each vertex has two nonopposite rays. It corresponds directly to $F_C$ in the expansion polyhedron. To represent it in the bounded polytope, use $F_{C\cup H}$. The union is pointed because all hull vertices are pointed automatically even with every edge present, and adding hull edges changes no interior vertex. Hull edges cross no segment. The two faces coincide exactly when $C$ already contains $H$.

Given the label set of a bounded face, write $S=G\setminus H$ for its non-hull edges. A cycle with $C\cup H=G$ must have degree two at the interior vertices of $S$. At hull vertex $v_i$, if $x_i$ indicates inclusion of edge $v_i v_{i+1}$ in $C$, the equations are
$$
x_{i-1}+x_i=2-\deg_S(v_i),\qquad x_i\in\{0,1\}.
$$
There are at most two candidate assignments, found by trying the value of $x_0$ and propagating. Check connectivity to test which is a Hamilton cycle. In fact at most one qualifies. If there are two degree assignments, they differ at every edge and alternate in complementary patterns. The hull has even size and every hull vertex has degree one in $S$. An interior cycle of $S$ prevents either candidate from connecting, while otherwise $S$ consists of vertex-disjoint paths pairing the hull vertices. The pairing is noncrossing and so contains a cyclically adjacent pair. The alternating hull matching that includes the edge of this pair closes its path as a separate component, leaving at most one connected candidate. Thus the map $C\mapsto F_{C\cup H}$ is injective and recognizing its image from a given labeled face takes polynomial time.

## Signed aggregation on the bounded polytope

Write $K(G)$ for the number of undirected Hamilton cycles contained in the graph $G$. For a cycle $C$, the bounded faces whose label sets contain $C$ are precisely the nonempty subfaces of $F_{C\cup H}$. The alternating sum of $(-1)^{\dim F}$ over the nonempty faces of a nonempty convex polytope equals one. Interchanging the finite sums gives
$$
N(P)=\sum_{F_G\subseteq F_H}(-1)^{\dim F_G}K(G).
$$
This cancels repeated pseudotriangulation support. The [incompatible-strip construction](euler.md#exponentially-many-triangulations-can-be-necessary) applies here as well: two polygons with crossing edges in their union cannot be supported by the same pointed pseudotriangulation. All $2^k$ polygons in that construction extend to pointed pseudotriangulations, so explicit summation still encounters exponentially many nonzero vertex terms.

## Face counts do not determine the answer

Here are two six-point sets in general position. Each has four hull vertices.
```text
A: (17, 9), (9, 28), (19, 0), (33, 1), (34, 16), (17, 21)
B: (16, 38), (17, 25), (8, 36), (31, 35), (15, 36), (15, 12)
```

In both cases the bounded face generating polynomial by number of non-hull edges is
$$
1+11t+46t^2+94t^3+95t^4+38t^5.
$$
The dimension of a face with $j$ non-hull edges is $5-j$. Thus both bounded polytopes have the same full $f$-vector and the same $h$-vector. All hull edges can be independently included or excluded in a pointed noncrossing graph. Consequently the edge-count generating polynomial for the full unbounded face poset is the displayed polynomial times $(1+t)^4$, again identical. Yet $N(A)=12$ and $N(B)=13$.

A finer generating function with one variable per input vertex could select degree two in the full pointed face family. That selection includes disconnected unions of cycles. For example, the boundary cycle on six convex vertices and the two disjoint triangles on consecutive triples both have degree two everywhere, and both correspond to faces of the same dimension. A connectivity filter is still needed. A plain rigidity-basis determinant also has an independent problem: crossing diagonals of a convex quadrilateral have independent rigidity rows, since their endpoint coordinate supports are disjoint. They extend to a basis of the full rigidity matrix, so its ordinary squared-minor generating determinant counts bases that cannot label any expansion-polyhedron face. These observations concern explicit face enumeration, unrefined face statistics, degree alone and an unfiltered rigidity determinant. They establish neither an obstruction to implicit evaluation of the signed sum nor hardness of counting selected faces.

Run `python3 -B verify_pointed.py` to check both histograms and polygon counts, and to test reconstruction from the bounded face labels. The histogram check tests edge crossings and forbids an incident triple when its triangle strictly contains the common endpoint. That test captures failure of pointedness by planar Carathéodory and general position.
