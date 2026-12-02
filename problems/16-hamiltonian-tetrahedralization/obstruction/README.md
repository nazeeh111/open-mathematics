# Limits of leaf and fixed-face obstructions

**Partial result.** Every convex 3-polytope has a vertex tetrahedralization with at most two degree-one vertices in its face-adjacency dual graph. Thus a counterexample cannot be certified solely by proving that every tetrahedralization has at least three leaves. The bound is sharp, as the triangular prism shows. These statements leave open the existence of a Hamiltonian path.

For simplicial polytopes a stronger conclusion holds. Starting from any vertex tetrahedralization, convex two-to-three flips can eliminate every bridge from the dual. [Bridge elimination proof](bridges.md)

## Proof of the leaf bound

Call a polytope vertex *simple* if it has three polytope-edge neighbors. A leaf tetrahedron has exactly three boundary triangles, with one vertex $x$ common to the three. In the triangulated link of $x$, the triangle representing the tetrahedron has all three edges on the boundary. The link is a triangulated disk (intersect the star with a plane cutting off a small neighborhood of $x$), and its triangles are connected by edge adjacencies (perturb a connecting arc to avoid the finitely many vertices). Thus this triangle is the entire link. Every polytope edge at $x$ belongs to the triangulation, so its degree is at most three. Its degree is at least three by full dimension. The leaf tetrahedron therefore consists of $x$ and its three polytope-edge neighbors.

For an apex vertex $v$, triangulate each polygonal facet avoiding $v$ by its own vertices, then cone these triangles from $v$. The triangulations agree on common facet edges. Rays from $v$ through interior points end on the union of these facets, giving a face-to-face covering by tetrahedra after taking closures. In this construction every tetrahedron contains $v$. Unless the polytope itself is a tetrahedron, the tip $x$ of a leaf must differ from $v$ because the tip occurs in only one tetrahedron. Consequently it is a simple neighbor of $v$. Distinct leaves have distinct tips.

* If there are no simple vertices, no tetrahedralization has a leaf.
* If the polytope has both simple and nonsimple vertices, connectedness of its edge graph gives an edge $vw$ with $v$ simple and $w$ nonsimple. Cone from $v$. Only its other two neighbors can be leaf tips.
* Suppose every vertex is simple. The tetrahedron has a one-vertex dual of degree zero. Otherwise at least one facet $F$ has four or more sides. Indeed if all were triangles, the degree and face counts would satisfy $3V=2E=3F$, whence $V=4$ by Euler's formula. Choose a vertex $x$ of $F$ and let $v$ be its unique neighbor outside $F$. Triangulate $F$ with a diagonal incident to $x$, for example by a fan from $x$. Cone from $v$. The diagonal is an additional triangulation edge at $x$, so $x$ cannot be a leaf tip. Only the other two neighbors of $v$ remain.

For the sharpness example take an ordinary triangular prism. All pairs of its vertices lie in a common facet, so its tetrahedralizations have no interior edges. Every boundary triangulation has eight triangles and twelve edges. If there are $t$ tetrahedra and $i$ interior triangles, Euler's formula for the ball gives $6-12+(8+i)-t=1$, and incidence counting gives $4t=8+2i$. Thus $t=3, i=2$. The connected dual has three vertices and two edges, so both endpoints are leaves.

For a simplicial polytope with more than four vertices the bound improves to zero. Two adjacent simple vertices would have the same two other neighbors, since both triangles at their common edge contain them. Their triangular links then force all four triangles of a tetrahedral sphere in the boundary. Every edge of this sphere already has both incident facets, and the boundary facets are edge-connected. This would make the polytope a tetrahedron. Hence pulling at any simple vertex gives no leaf. The case without simple vertices is covered above.

## Limits on forced interior triangles

Let $S$ be a fixed set of vertex triples. If every tetrahedralization contains at least $k$ members of $S$ as interior triangular faces, every vertex belongs to at least $k$ triples of $S$. Indeed cone from each vertex $v$ in turn. Every interior face of the resulting triangulation contains $v$, because the triangular face of each tetrahedron opposite $v$ lies on the boundary. Double-counting incidences gives $3|S| ≥ k|V|$. In particular any single proposed interior separator triangle can be avoided by coning from a vertex outside its triple.

## Exact enumeration on rational input

Run these commands from this directory with Python 3, using only the standard library.

```sh
python3 enumerate.py | diff - cube.json
python3 enumerate.py prism.json | diff - prism-counts.json
```

The default cube uses binary triples in lexicographic order, numbered 0–7. Custom input follows the format in `prism.json`. Supply distinct extreme points in three dimensions as integer coordinates or quoted rational numbers. The enumerator accepts facet coplanarities and internal coplanarities. The algorithm is exponential and is intended for small instances.

| Cube tetrahedra | Has a Hamiltonian path | Has no Hamiltonian path |
| --- | ---: | ---: |
| 5 | 0 | 2 |
| 6 | 52 | 20 |

These are counts of labeled tetrahedralizations, each classified by exhaustive graph search. The known total of 74 gives an independent cross-check. For each category the saved JSON includes one example. In the Hamiltonian category it lists the tetrahedra in path order. [Cube triangulation counts](https://www-lipn.univ-paris13.fr/~pournin/tesseract.html)

The stored six-cell negative example also shows why the leaf bound alone cannot force a path. Number the cells 0 through 5 in the listed order. Cells 1, 2, 4 and 3 form a four-cycle in that order, and 0 and 5 are leaves attached at 1 and 4. A spanning path would have to travel through the cycle between opposite vertices 1 and 4. A path covering all four vertices of a four-cycle has adjacent endpoints, a contradiction. The same cube also has the explicit spanning path in the other example.

### Why the search is exhaustive

1. Enumerate every affinely independent four-subset. Two candidates are compatible exactly when their geometric intersection is the convex hull of their shared vertices (possibly empty). To test this, use rational row reduction to enumerate all minimal affine dependences, called circuits, among at most five points. Each has unique coefficients up to scale. Reject a pair when one sign class of a circuit lies in the first tetrahedron and the other class lies in the second, in either order. The two sign classes span intersecting convex hulls by normalization of their coefficients. Such a witness cannot represent a point of the shared face because barycentric coordinates in each tetrahedron are unique and the two supports are disjoint. Conversely, two barycentric descriptions of a point outside the shared face give a nonzero affine dependence after cancellation, positive on the first tetrahedron and negative on the second. Among dependences with signs contained in this pattern take one with smallest support. If its nullspace on that support had dimension greater than one, one could move along an independent null vector to a first zero coefficient without changing any other sign, reducing the support. Hence this dependence is a circuit, of size at most five by affine rank four. A singleton sign class detects an input vertex in the convex hull of other input points.
2. An exposed triangle of a partial selection requires a second tetrahedron exactly when the input has vertices strictly on both sides of its plane. Otherwise the triangle belongs to a supporting facet. For each possible least-index tetrahedron, start with it and repeatedly choose a still-exposed interior triangle by the deterministic minimum-branching rule in the code. Branch on every compatible tetrahedron incident to that triangle. Pairwise compatibility gives a geometric simplicial complex and prohibits three tetrahedra on the same face. Any completion has exactly one choice on the selected face. Thus it follows a unique branch under its least-index root.
3. A nonempty selection with no exposed interior triangles fills the hull. If it left a gap, choose interior points in the gap and in a selected tetrahedron and perturb the connecting segment to avoid all edges and vertices and cross triangle planes transversely. The first exit from the selected union would pass through an exposed interior triangle. Conversely a complete tetrahedralization has no exposed interior triangles. Thus the stopping rule is exact.
4. In each resulting complex connect tetrahedra sharing three vertices. Enumerate simple paths from every possible start, returning success exactly when all tetrahedra have been visited. There is no restriction to regular, pulling or flip-reachable triangulations.

These Python results and the geometric arguments above have not been formally verified in Lean. No priority claim is made for the partial observations.

## What coordinate searches can certify

For each fixed number of labeled vertices, the existence of a counterexample is a decidable sentence over the real closed field of real numbers. Here is a direct encoding that also covers coplanarities. Quantify a list of real coordinate triples. Require full dimension by a nonzero tetrahedron determinant. Require each vertex to be outside the convex hull of the other vertices. Membership in a specified convex hull is expressed by existential nonnegative barycentric weights summing to one and three coordinate equations.

For each subset of the finitely many four-subsets of the labels, form the following test. Every selected tetrahedron has nonzero determinant. For each pair, their geometric intersection equals the convex hull of their common labels, with an empty common-label set interpreted as the empty set. Every point of the input hull belongs to at least one selected tetrahedron. These conditions use only real-field formulas and characterize face-to-face vertex tetrahedralizations. For each selection whose combinatorial face-adjacency graph has a Hamiltonian path, require that this test fail. The conjunction over selections is finite and depends only on the fixed number of labels. Quantifier elimination decides its existential closure. If it holds over the reals, it also holds over the real algebraic numbers, since both are real closed fields. Conversely algebraic witnesses work over the reals by the same transfer with their coordinates as parameters. Thus a search enumerating all real algebraic coordinate lists and deciding the finite tests would eventually discover any counterexample. Its running time offers no practical bound. No quantifier-elimination implementation or exhaustive all-size run is asserted here. [Tarski's decision method](https://www.rand.org/pubs/reports/R109.html)

If no four vertices are coplanar, a counterexample would also have a rational realization. All four-point determinant signs persist in an open neighborhood of its coordinates. Each five-subset has a unique dependence up to scale, with signs given by its alternating four-point minors, and there are no smaller circuits. Thus both tetrahedron compatibility and extremality persist by the circuit test above. Supporting triangle tests use just the same signs. The enumeration and dual adjacencies therefore stay identical throughout this neighborhood, which contains rational points. When coplanarities occur, this last open-neighborhood argument does not establish rational realizability.

The [algebraic decision program and polynomial-family sweep](../specialization/irrational/) now implement the signed-circuit test for algebraic coordinates and the simultaneous determinant-sign stratification of a closed real parameter interval.
