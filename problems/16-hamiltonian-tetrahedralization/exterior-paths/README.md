# Joining prescribed exterior paths in Hamiltonian tetrahedralizations

[Paper](../exterior-paths.pdf) · [LaTeX](../exterior-paths.tex) · [arXiv source](../exterior-paths-arxiv.tar.gz) · [Lean proofs](lean/README.md)

For each prescribed pair of triangular facets add a node to the mesh dual. Its neighbors are the owners of the two facets, or the single owner if the two coincide. Either end of the path may be at an added node. The exterior paths are already given, and each must survive as one interval.

**Every partial pairing works through seven vertices.** Two eight-vertex marked boundaries need geometry. For the octahedron with tips on opposite faces the three diagonals must avoid concurrency. For the tetrahedron with a tip on each face the arrow test in the paper is exact. In the latter case success forces a single 15-cell mesh. In either exceptional case, realizing the pairs as six two-cell caps permits a repair with just one exterior cell lost. Under the insertion assumptions in the paper this also gives a traversal when the core has polygonal facets.

These obstructions have prescribed exterior data. They leave TOPP 29 open.

## Replaying the boundary classification

Run with C++17 and Python 3.10 or newer, with assertions enabled. The programs need only the standard libraries and the supplied input files. Use a fresh directory for build outputs. From this folder run

~~~sh
mkdir -p build
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic universal.cc -o build/universal
python3 -B boundary.py > build/list.txt
build/universal < build/list.txt
python3 -B exchange.py
python3 -B audit.py
python3 -B expanded.py
~~~

- [boundary.py](boundary.py) builds all boundary types with four through eight vertices. For each one it tries polygon triangulations and oriented cell lists with at least one outer triangle on every cell. It checks the boundary reconstruction separately from the search. It emits each triangle and tetrahedron as the sum of powers of two for its vertex labels. The two exceptional pairings are determined by the face incidences.
- [universal.cc](universal.cc) reads those lists and tries every pairing on the actual triangular facets. There are 301 boundaries, 11,797 cell lists and 2,472,825 tests. In 461,603 tests the boundary has a polygonal facet. The only two unresolved cases of this boundary-only search are the marked tetrahedral and octahedral examples. The assertion checks identify the full matching for each. The generator is part of the check, so regenerate the stream from source for each verification.
- [exchange.py](exchange.py) checks the tetrahedral proof tables, the nine-point certificate, the 14-site coordinates and 24 labeled traversals. Each of the twelve exterior cells is the unique loss in two orders. The tetrahedron labels in this script distinguish case. A two-letter capital word denotes an exterior node.
- [audit.py](audit.py) checks the octahedral argument on eleven concurrent configurations and four skew ones using exact determinants, compatibility, mesh generation and a path test. [expanded.py](expanded.py) tests three actual fourteen-vertex examples, including a zero first coordinate, and checks the two repair orders. These two programs are additional examples for a geometric proof.

## The general-position count

The sign enumeration precedes realizability tests. At eight vertices one of the 36 formally exceptional sign patterns has a strict product contradiction. Thus **35** exceptional order types actually occur.

| Vertices | Formal sign types | Realized | Hulls | Partial matchings per type |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 1 | 1 | 10 |
| 5 | 1 | 1 | 1 | 76 |
| 6 | 2 | 2 | 2 | 764 |
| 7 | 30 | 30 | 5 | 9,496 |
| 8 | 4,788 | 4,743 | 14 | 140,152 |

There are 671,334,270 formal type–matching tests and 665,027,430 realized tests across all five orders. The mesh totals, counting the same list separately for each type on which it occurs, are 654,720 formal and 648,855 realized. For the exceptional boundary the corresponding type counts are 37 and 36, and the mesh counts are 4,880 and 4,752. Only the realized columns refer to polytopes. No classification from an external database is needed.

### Regenerating the sign list

Use a C++17 compiler and Python 3.10 or later. The programs need only their standard libraries. From this directory run

~~~sh
mkdir -p build
c++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o build/verify
build/verify > build/replay.txt
cmp build/replay.txt verify.txt
python3 -B stacked.py > build/replay-stacked.txt
cmp build/replay-stacked.txt stacked.txt
python3 -B motion.py > build/replay-motion.txt
cmp build/replay-motion.txt motion.txt
~~~

Use assertions throughout. The C++ program refuses a build with NDEBUG. The Python programs refuse optimized execution. The files [points.txt](points.txt) and [impossible.txt](impossible.txt) supply integer witnesses and impossibility certificates. Both are checked against the regenerated complete list. No numerical optimizer or tolerance enters the verification.

* [verify.cpp](verify.cpp) performs the complete enumeration. [verify.txt](verify.txt) gives counts for each triangular boundary, the exceptional positive sign vector, and all 36 formal failures with matching, status and mesh count.
* [stacked.py](stacked.py) reads only the integer points. It independently recovers the relevant hulls, enumerates meshes by maximal cliques and volume, and counts paths by forced components. [stacked.txt](stacked.txt) records all 4,752 mesh checks and gives a distribution by the number of arcs.
* [motion.py](motion.py) uses two small coordinate examples and the second checker. [motion.txt](motion.txt) gives the unique positive mesh and a complete order.

## Why the sign list covers the input

A subset of labels is encoded by the integer sum of their distinct powers of two, starting at label zero. List the four-subsets by increasing mask, with the labels in each subset increasing. Each sign word is the corresponding list of determinant signs. Its length is \(\binom n4\). Reversing all signs allows normalization to a positive first bracket.

Deleting any vertex preserves convex position and general position. Starting with a single tetrahedron, extend every representative by one last label. The extension routine tries both signs at each new four-subset, omitting exactly the assignments ruled out by the following tests on sets containing the new label. Old sets were tested at the previous stage.

1. In the affine dependence of five points the coefficients are the alternating signed four-point minors. Their positive and negative parts both contain at least two points, since a singleton would be a convex combination of the rest. Thus they split two against three.
2. With \(ij\) fixed, the three-term determinant identity is
\[
 [ijab][ijcd]-[ijac][ijbd]+[ijad][ijbc]=0.
\]
All entries are nonzero. The three signed terms cannot all have the same sign. For each six-subset and each common pair \(ij\) one order of the remaining four suffices, since the alternatives just permute the terms up to simultaneous reversal.

A forbidden pattern is stored at its last sign variable. At a full extension a triple is supporting exactly when each remaining point gives the same sign in the last position. The supporting triangles must use every point, number \(2n-4\), and have exactly two incidences at each edge they use.

To canonicalize a representative, start at each supported triangle in all six orders. Assign its three vertices labels 0,1,2 in that order. Scan the ordered list of numbered pairs by increasing larger label and then increasing smaller label. At the first hull edge with exactly one unnumbered opposite vertex, number that vertex and restart. This reaches every vertex of a real input. Indeed, until all vertices are numbered, connectedness of the triangular boundary dual gives an edge between a fully numbered and a partly unnumbered face. The rule is equivariant under any relabeling of the original vertices. Among all starts minimize first the integer mask of the supporting triples, then the transported sign word normalized at 0123. A relabeling permutes starts, and equality of canonical words supplies a relabeling, possibly with reflection. Consequently every real input survives exactly once. In particular, retaining just one representative before each extension cannot lose a future input. This argument only requires necessary tests at intermediate stages.

### Positive certificates

Each line in [points.txt](points.txt) has \(n\) followed by the \(3n\) integer coordinates in label order. The verifier recomputes every signed determinant, checks nonvanishing and the canonical word, and matches the word to the enumeration. The magnitude of each coordinate is at most 100,000. Six products of three differences are bounded in absolute sum by \(6(200000)^3<2^{63}\), so signed 64-bit arithmetic suffices.

### Negative certificates

Each line in [impossible.txt](impossible.txt) starts with a 70-character sign word. Every subsequent five integers \(w,u,v,x,y\) give a positive integer weight and four zero-based indices into that word. They specify
\[
              |D_uD_v|>|D_xD_y|.
\]
To verify a comparison recover the common labels \(ij\) and the remaining \(a,b,c,d\) so the four indicated brackets have label sets \(ijab,ijcd,ijac,ijbd\). Transport signs to the displayed orders. The two products \(P=[ijab][ijcd]\), \(Q=[ijac][ijbd]\) have the same sign. The third product \(R=[ijad][ijbc]\) has the opposite sign. Since \(P-Q+R=0\), this forces \(|P|>|Q|\). Multiply all inequalities on the line raised to their indicated weights. Every absolute determinant occurs equally often on the two sides, giving a contradiction. All 45 lines pass, and together with the positive witnesses they partition the complete enumeration. The weights are one or two.

The witness search used approximate projection steps on determinant constraints. A linear feasibility search suggested the product comparisons. Both discovery methods are dispensable because the supplied certificates are checked exactly.

## Why all meshes are covered

For two tetrahedra, failure to meet in exactly their common face is equivalent to a five-point affine dependence with its two positive and negative supports contained in the respective tetrahedra, possibly after swapping them. For necessity take two convex representations of a point outside the common face and subtract, cancelling shared coefficients. Among dependencies supported there with the same weak signs take one with minimum support. If that support were not minimal among all affine dependencies, a suitable multiple of a dependence on a proper subset could be subtracted until one entry vanished while preserving the weak signs. General position makes a minimal dependence have exactly five terms. Conversely the two normalized signed parts give a common point. If it were in the common face, uniqueness of barycentric coordinates in each tetrahedron would put both supports inside that face, contradicting affine independence.

The primary checker removes every such incompatible pair. It starts a triangular boundary mask with the hull triangles. Adding a tetrahedron toggles its four triangles. Pick any required triangle and branch on every still compatible tetrahedron containing it. In a mesh completion one such tetrahedron must occur. The choice of the triangle with fewest options only changes search order. A zero mask is sufficient. By compatibility, at most one cell can be incident from either side of a triangle. Thus every hull triangle is covered once and every used nonhull triangle twice, on opposite sides. Intersection with a generic line, avoiding edges and vertices, shows that the coverage count stays constant at internal crossings and equals one inside the hull. Closure gives coverage everywhere. With \(e\) internal edges there are exactly \(n-3+e\) cells, by Euler's formula for the ball and double counting faces. The boundary already uses \(3n-6\) edges, leaving at most ten internal edges at order eight. Thus there are at most fifteen cells.

## Why all partial matchings and paths are covered

At the least free boundary triangle the recursion either leaves it unmatched or pairs it with each other free triangle. This lists every partial matching exactly once. The number on \(s\) faces is \(I_s=I_{s-1}+(s-1)I_{s-2}\) with \(I_0=I_1=1\).

Each mesh gives the ordinary dual by shared triples and the owner of each boundary triangle. The checker constructs the actual augmented graph and searches for a spanning path. If a degree-one vertex exists, orient the path to start at one such vertex. Otherwise try every start, including every added vertex. In the remaining induced graph, an isolated vertex is impossible if more than one vertex remains. At most two leaves are possible, and when there are two, the next vertex must be one of them. These tests are necessary for the remaining suffix and every other continuation is tried.

One preliminary count prunes impossible searches. Let \(s\) count the added vertices with just one neighbor. Each must be an endpoint. If an ordinary vertex has \(k\) different exterior neighbors, at least \(\max(0,k-2)\) of these graph edges must go unused. Each such unused edge needs an exterior endpoint of degree two in the graph. There is at most one unused edge at any exterior vertex. Hence
\[
             s+\sum_{\rm ordinary}\max(0,k-2)\le 2
\]
is necessary. Every reported positive path is checked for distinct vertices and adjacency.

For speed, group the types by the labeled boundary. The same labeled mesh has exactly the same graph and owners wherever it occurs. A successful test certifies every type in its occurrence set for that matching. A negative test rules out just that mesh. An unresolved type is declared a failure only when every one of its meshes has been tested for the same matching. The separate central-edge test scans every mesh on that hull, without this compression.

## Independent test on the exceptional boundary

The Python checker first identifies the four degree-six vertices and their opposite degree-three tips from the coordinates. It detects tetrahedral conflicts by direct strict segment-triangle piercing tests. The circuit argument above proves completeness. A mesh is a maximal clique of compatible cells, since a further positive-volume cell would overlap its interior. The checker enumerates maximal cliques, retains exactly those with the same total volume as the cone, and verifies the boundary multiplicities. It recovers the marked sides directly from the two central labels of each facet.

For each exterior vertex it chooses all possible sets of used incident edges, with one used neighbor at a terminal and two distinct neighbors otherwise. At most two can be terminals. The forced graph must have maximum degree two and no cycle. Its components, including isolated ordinary vertices, must appear as whole consecutive pieces of any completion. A subset recurrence tries the two orientations of each nonsingleton component and joins pieces only across ordinary shared faces. This counts vertex sequences, so dividing by two counts paths modulo reversal. No use of a particular cone or regularity assumption restricts either mesh enumeration.

## A single moving coordinate

Use \(A=(8,0,0), B=(0,8,0), C=(0,0,8), D=(0,0,0)\) and
\[
 a=(-1-t,5,2),\quad b=(2,-1,5),\quad c=(2,2,-1),\quad d=(5,2,2).
\]
For \(0\le t\le1\) the only determinant that changes sign is \([C,a,b,c]=9-15t\). Every bracket is affine in \(t\), so checking the endpoints suffices. The supporting triples stay strictly supporting for the entire interval. At \(t=0\) there are 137 meshes, with one success. At \(t=1\) there are 135 meshes, with no success. The successful path is printed in [motion.txt](motion.txt). Two letters stand for the added vertex at a central edge. The two terminal pairs have coinciding owners, and the eight orders do not distinguish parallel edges.

The tetrahedral test succeeds exactly for \(t<3/5\), including the assertion of failure at \(3/5\). Indeed a mesh at the singular value would persist under sufficiently small generic perturbations to the failing side. To see persistence when the simplicial boundary stays fixed, orient all cells consistently. Their nonzero orientations persist, and the formal boundary still cancels internally and agrees with the hull. Along a generic directed line, signed crossing counts give multiplicity one inside the hull and zero outside. The cells have disjoint interiors. In general position, any other improper intersection would contain a minimal signed dependence of size five as above, hence a piercing between an edge of one cell and a triangle of the other. Such strict piercing forces an interior overlap. Thus the perturbed list remains a mesh, with the same graph and owners.

The same persistence argument excludes **every nongeneric realization with this boundary and this particular matching**. In the indicated positive realization, [motion.py](motion.py) performs all 24 simultaneous relabelings of the central sites and tips. It obtains six distinct normalized sign words and six distinct successful cell lists in one-to-one correspondence. They exhaust the labeled possibilities since the census has only one successful unlabelled type on this boundary and matching, with exactly one successful mesh. A fixed successful list would persist on both sides of any coplanarity. The central tetrahedron cannot be coplanar since all six central edges are hull edges. Perturbing across the coplanarity would give two different words normalized at this tetrahedron for the same list, which is impossible. No assertion about other nongeneric boundaries or other nongeneric matchings is needed here.
