# Small examples excluding every straight line

The two integer point sets in [verify.py](verify.py) each admit a vertex-only Hamiltonian tetrahedralization. For **every** tetrahedralization of either set, there is no affine line that meets all open tetrahedron interiors. The 11-vertex example drops label 4 from the 12-vertex example. No minimality claim is made.

| Vertices | All labeled tetrahedralizations | Survive the independent tests at every vertex | Excluded by the parity test |
| ---: | ---: | ---: | ---: |
| 11 | 56,609 | 107 | 107 |
| 12 | 538,344 | 31 | 31 |

**Necessary sign tests.** A line hitting all tetrahedron interiors may be perturbed slightly while preserving those strict intersections. Choose it skew to every vertex-pair line. Fix an orientation of the line, with direction d and a point p on it. For distinct input vertices v,w let the sign at v against w be the sign of the scalar triple product of d, v−p and w−p. None vanishes. Interchanging v,w reverses its sign. The signs at v partition the other vertices by the plane containing v and the line.

If a tetrahedron vabc is hit in its interior, the plane at v must strictly separate some of a,b,c from the others. Indeed an interior hit is a strict convex combination of v and a relative interior point of abc. The plane contains that relative interior point and contains none of the three corners. This necessary test must hold simultaneously for every tetrahedron incident to v.

For one vertex, vary the oriented plane through it. Its normal direction travels on a sphere partitioned by the great circles perpendicular to the other vertex directions. Each region has a corner at the intersection of two circles; no three circles meet there, by the four-point determinant check. The signs of all other vertices at this corner are oriented four-point determinant signs. Taking the four adjacent choices for the two vanishing signs and identifying globally reversed rows therefore enumerates every possible unoriented partition. Retain just those rows which split each opposite triangle at the vertex.

For three vertices a,b,c, compare at each one the signs against the other two. The product of the three comparisons must be negative: each unordered pair contributes two opposite signs. Equivalently there must be an odd number of local disagreements. If every remaining row at each of the three vertices forces a comparison and the number of forced disagreements is even, the rows cannot come from any line. This test uses only within-row comparisons and hence is insensitive to reversing individual rows.

**Geometry and enumeration.** The checker uses uniform signed affine circuits for face compatibility, validates general position and extremality, and branches on the still-exposed interior triangles. Empty local partition domains prune branches, since adding tetrahedra can only remove partitions. The optional full count runs the enumeration without these cuts. The [exhaustiveness argument](../../obstruction/README.md) covers the least-cell roots, deterministic exposed-face choice and stopping rule. Every surviving mesh in the table has a conflicting triple. The same checker lists and validates an actual spanning order of the tetrahedra obtained by coning from vertex 0: 13 cells on the smaller example and 15 on the larger.

Run `python3 verify.py --full-count` here with assertions enabled. The parity test is only a necessary condition in general. Its failure on every surviving mesh is what makes these two exclusions exhaustive.
