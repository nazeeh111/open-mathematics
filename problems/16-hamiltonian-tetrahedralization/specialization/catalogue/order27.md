# One polygonal facet through 27 vertices

**Theorem.** Every convex 3-polytope on at most 27 vertices with at most one nontriangular facet admits a vertex-only tetrahedralization whose face-adjacency dual graph has a Hamiltonian path. The polygon can have any number of corners. The proof permits nonfacial coplanarities. The catalogue and finite attachment checks are computer-assisted.

The [26-vertex theorem](README.md) covers smaller hulls. The [simplicial case at order 27](../../catalogue/order27.md) uses the same cyclically four-connected catalogue and triangular gluing. For the remaining case write Q for the exceptional true facet. A degree-three vertex can be deleted and restored by the [degree-three lemma](../../construction.md), including when the restoring segment meets an edge. Deletion cuts off a tetrahedron, introduces a triangular face, and can only shorten the other old incident facets. Hence a degree-three vertex of the original 27-vertex hull reduces this theorem to order 26.

## A fan without new separating triangles

Assume first the original true edge graph has no nonfacial 3-cycle and minimum degree at least four. Call a pair of nonconsecutive corners of Q bad if it has a common neighbor outside Q. If any bad pair exists, take a bad pair a,b minimizing the number d of sides in the shorter intervening boundary arc. Choose a common outside neighbor w. In the closed boundary disk complementary to the interior of Q, the arc a,w,b separates the two open boundary arcs from a to b. Fix an interior corner v on the short arc.

The corner v is not adjacent to w. For d at least three this would give another bad pair of shorter distance by taking v and one of a,b at distance between two and d−1 along the short arc. For d=2, adjacency would give two cycles avw and vbw, which by hypothesis are facial triangles. Together with Q they exhaust the vertex figure at v, leaving it degree three. Both possibilities contradict the assumptions. Any bad pair from v to another vertex of the short arc, including a,b, would have distance smaller than d. Any bad pair from v to a vertex strictly on the other arc would have to cross a,w,b in the disk. A two-edge path realizing it can meet that arc only at its middle vertex w, which was just excluded. Thus v belongs to no bad pair. If there are no bad pairs, any corner has this property.

Fan Q from such a corner v. Every 3-cycle containing a new diagonal and an outside vertex would give a bad pair with endpoint v. Every 3-cycle entirely in Q is a fan triangle, since no nonconsecutive corners were true edges and every added diagonal has endpoint v. Therefore the completed spherical triangulation K has no separating triangle and is four-connected. Equivalently its cubic boundary dual H is cyclically four-edge-connected: a nontrivial three-edge cut in the cubic dual corresponds to a nonfacial primal triangle, and a trivial cut separates one node.

There are 50 nodes in H. If H is Hamiltonian, the [leaf-region argument](README.md#geometric-argument) gives a cone apex at v or outside Q, using minimum degree four in the original hull. Otherwise McKay's cyclically four-connected order-50 catalogue lists H among 126 records. For every record the [independent checker](../../catalogue/order27-paths.py) verifies a set of faces whose deletion leaves a spanning path. For every vertex of K, at least one corresponding good apex is that vertex itself or is not its neighbor. The 433 certificates cover all 3,402 choices of center across the catalogue. Apply this to v. All corners of Q other than v are its neighbors in K, so the selected apex is v or is outside Q. All triangles of the antistar then yield positive-volume cells, with the required order, by the fan-coning proof. This use of K requires only its embedding and its stated triangulation of the true polygon.

## True triangular cuts

If the hull has a nonfacial triangle of true edges, split along that triangle and continue in the pieces. The planes exposing its three edges cut out precisely that triangle in the section plane. Capping each side introduces just the section as a facet. All surviving edges and all cap sides are true edges of the original hull. Each original facet is on one side: otherwise its interior would intersect an open segment of a true cap edge, contradicting exposure. Thus exactly one piece retains Q. The final pieces have no nonfacial triangles in their true edge graphs and form a tree under joining their caps. A connected partial assembly is convex as an intersection with the halfspaces at its remaining cuts. If its pieces have vertex counts m_i, the original order is three plus the sum of m_i−3, by adding one piece and identifying its three cap vertices at each step.

Root at the piece containing Q if all simplicial pieces have at most 18 vertices. This root is a proper piece, hence has at most 26 vertices and admits a Hamiltonian mesh by the previous bound. Attach the simplicial pieces in tree order by the [triangular-section attachment theorem](../../gluing/boundary-splice.md). Its contact tests cover every triangular facet of every primitive simplicial chamber of size at most 18, as well as the tetrahedron.

Otherwise take a simplicial piece with at least 19 vertices for the root. It has at most 26, so the [simplicial bound](../../catalogue/) gives a Hamiltonian mesh. Every other piece has at most 11 vertices by the count above. The simplicial pieces again pass the attachment test. For the piece retaining Q, the finite check below gives every prescribed pair on each triangular cap. Using a polygon fan amounts to subdividing just that exterior facet before the matching-boundary splice. The host owner tip is strictly on the inner side of its supporting plane, by the [true-edge section argument](../../gluing/boundary-splice.md). Every cone on the subdivided facet has positive volume. All pending cap triangles are preserved, so the entire assembly has the required path.

## The one-polygon attachment check

Use plantri to generate all convex polyhedral graphs on each specified order, using their spherical rotations. Keep precisely the graphs with a single face of size greater than three and no nonfacial 3-cycle. Try each center of a fan on that polygon. The Hamiltonian cycles of the resulting triangle dual give the cap-side pairs used at each actual triangular cap. Accumulate these pairs over the fan choices. Every retained cap attains all three pairs, so the matching-boundary splice alone suffices for these small pieces. Each cap can select its own polygon fan when its piece is attached. The input includes vertices of degree three. A host path endpoint can use any extension of its one required contact to a pair.

| Vertices | All polyhedral graphs | Retained pieces | Marked triangular caps |
|---:|---:|---:|---:|
| 5 | 2 | 1 | 4 |
| 6 | 7 | 2 | 11 |
| 7 | 34 | 4 | 29 |
| 8 | 257 | 13 | 119 |
| 9 | 2,606 | 41 | 454 |
| 10 | 32,300 | 162 | 2,106 |
| 11 | 440,564 | 698 | 10,436 |

From the problem directory, with Python 3.10 or later, a C++17 compiler, [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) and [McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), run

~~~sh
python3 catalogue/order27-paths.py /path/to/nonham50c4.pc
for n in 5 6 7 8 9 10 11; do
  plantri -pc3m3a "$n" | python3 specialization/catalogue/order27-caps.py "$n" || exit 1
done
~~~

The first command pins the input SHA-256, regenerates paths and verifies every graph partition, cyclic face step, path edge and fan-center condition. The second checks graph counts and cap coverage. The completeness of McKay's 126-record census and the plantri enumeration are external dependencies. The seam and safe-fan arguments and the order-27 one-polygon conclusion are outside Lean.

Nazeeh Abdul-Hadi selected the unrestricted problem, defined the all-tetrahedralizations standard for a negative result, and requested reproducible verification. OpenAI Codex developed this finite extension, wrote the checks and replayed them. The unrestricted question remains open.
