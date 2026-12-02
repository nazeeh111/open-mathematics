# Triangle-free polyhedra with at most two facets of size six or greater

Every convex 3-polytope with triangle-free skeleton and at most two facets of size at least six admits a vertex-only tetrahedralization with a common apex and a Hamiltonian path through shared triangular faces. This includes arbitrarily large exceptional facets and imposes no upper bound on vertex degree.

Assign to each vertex the curvature
\[
 K(v)=1-d(v)/2+\sum_{F\ni v}1/|F|.
\]
Euler's formula gives total curvature two. A positive-curvature vertex outside the exceptional facets has degree three, since every face has at least four sides and $K(v)\le1-d(v)/4$. Its incident facets have four or five sides, so the sum of their sizes minus two per facet is at most nine. This is exactly the rim length of the disk of facets avoiding the vertex. The [short-rim theorem](girth.md) supplies a Hamiltonian cone.

Suppose all vertices outside the exceptional facets have nonpositive curvature. For a vertex on $h\ge1$ exceptional facets, the curvature after subtracting their reciprocal-size contributions is at most
\[
 1-d(v)/2+(d(v)-h)/4 = (4-d(v)-h)/4\le0 .
\]
Each exceptional facet contributes exactly one in total when its reciprocal size is summed over its boundary. The total two therefore forces exactly two exceptional facets and equality at every vertex. At an exceptional rim vertex, equality requires degree three, membership in exactly one exceptional facet, and two incident squares. The two exceptional facets are disjoint. At a vertex off both rims, degree three would give curvature at least $1-3/2+3/5>0$, and degree five or higher would give negative curvature. Equality therefore means degree four with four incident squares.

If any vertex lies off the two exceptional facets, its four squares give rim length eight. The short-rim construction applies directly at this vertex. If all vertices lie on the two exceptional facets, the equality conditions give degree three at every vertex, so the [simple-polytope theorem](README.md) applies. Equivalently the [two disjoint facets construction](../two-facets.md) gives a path using just their vertices. These cases exhaust the equality possibilities in every realization.

The [constructor](girth.py) also handles an ordinary prism with two large caps directly. At a bottom vertex the facets through the apex are its bottom cap and two consecutive squares. The only off-rim vertices in the base disk are among the top vertices of degree at most three, and the rim has no chords. The two-run coloring therefore extends by peeling. For completeness, in the equality case with all vertices on the caps every lateral facet is a square. The non-cap edge from each rim vertex matches it to a vertex of the other cap, since an edge joining vertices of one convex facet is a side of that facet. These matching edges and the square incidences give precisely the combinatorial prism.

Nazeeh Abdul-Hadi specified the universal problem and the all-mesh standard. OpenAI Codex derived this class from the short-rim criterion and the curvature count.
