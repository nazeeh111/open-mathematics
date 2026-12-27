# Corner assignments and marked insertion

[Preprint](../corner-assignments.pdf) · [LaTeX source](../corner-assignments.tex) · [arXiv source package](../corner-assignments-arxiv.tar.gz) · [Lean scope](../lean/README.md#corner-assignments)

A traversal visits each tetrahedron exactly once, using a whole triangular face at every step. When inserting across a triangular section, the two contacts of the old cell determine the end faces of the replacement. The paper uses the [eight-vertex seam example](../gluing/seam.md) to explain why the contacts matter. Its sufficient condition applies to the given coordinates, including with polygonal facets. It leaves [TOPP 29](https://topp.openproblem.net/p29) open.

## Results

* Theorems 1.1 and 2.4 characterize and count representations of simple cycles that take a prescribed turn and meet every face of a cubic polyhedral graph. The turn is fixed throughout the count. Individual triangles can be excluded from the list of possible omissions.
* Theorem 1.2 gives a matching with distinct local labels. Theorem 4.2 turns a set of permitted gap corners into a marked insertion. A gap at one chosen corner can exclude a conflict in an adjacent triangle even if gaps at other corners of that triangle are permitted.
* Theorem 5.1 and Proposition 5.2 treat all strict simultaneous rounds from a fixed cone, counting the move set together with the marked order. Theorem 5.3 gives a local test for one circuit. Proposition 5.5 gives an exact cover by disks and edges. These results also account for missed fans.
* Theorem 1.3 separates the minimum number of strict flips from the minimum number of parallel rounds. The two minima are for the indicated cone and end faces. The old exterior cells are retained.

## Replay

Use the standard library of Python 3.10 or newer with assertions enabled. Run from this directory.

```sh
python3 covers.py
python3 make.py | cmp - splices.json
python3 verify.py
```

[angular.py](angular.py) constructs incident pairs and also enumerates cycles by connected colorings. The search for a set of permitted corners can take exponential time. With the set given and the component test satisfied, the assignment step is an ordinary bipartite matching with auxiliary requests. [rounds.py](rounds.py) constructs the marked paths and counts extra disjoint flips by a matching recurrence on a path.

[covers.py](covers.py) forms all disk and edge rows on each of six spheres and compares exact covers with connected colorings, including costs. It also checks the multiplicities against all reduced assignments. The spheres are a tetrahedron, four successive subdivisions of triangular faces of a tetrahedron, three bipyramids and the sphere in (6). Each appearance of a cycle with a different turn counts separately.

| Sphere | Turns | Cycles | Meeting every face | Reduced assignments |
| --- | ---: | ---: | ---: | ---: |
| Tetrahedron | 12 | 24 | 24 | 24 |
| Four subdivisions | 36 | 684 | 516 | 1,064 |
| Square bipyramid | 24 | 168 | 144 | 192 |
| Pentagonal bipyramid | 30 | 380 | 320 | 500 |
| Heptagonal bipyramid | 42 | 1,722 | 1,512 | 4,018 |
| Sphere in (6) | 48 | 3,765 | 2,922 | 6,696 |
| **Total** | **192** | **6,743** | **5,438** | **12,494** |

## Geometric certificates

[make.py](make.py) produces [splices.json](splices.json). Each entry gives homogeneous rows with positive last coordinate, a triangulated boundary, the marked rim, the old order, the cycle and its red side, successive sets of flips and the new order. The rows use zero-based indices. Divide the first three coordinates of each row by the fourth. The first and last cells of the old order are the two exterior cells in every certificate.

[verify.py](verify.py) reads the file independently of all three construction modules. It uses the [signed circuit routine](../attachments/check.py) and the [solid checker](../crossings/solid.py). The replay checks supports, extreme sites, positive volume, common-face intersections, total volume, both marked faces and adjacency of the full orders. Each round starts from the previous result. Each move passes a five-point cofactor test and a separate equality of the two affine descriptions of the intersection. The files also check both meshes on the marked side without the exterior.

For the two 13-vertex cases the verifier tests 242 and 194 disjoint schedules, respectively. For each actual mesh it counts marked Hamiltonian paths by recurrence on the last cell and the unused set. The counts at orders one through five in the flip variable are $(19,59,63,36,5)$ and $(18,52,51,29,4)$. The starting cone fails in each case. In the second case the facet on $0,1,2,5$ has diagonal $01$ in the starting triangulation. The polynomial keeps that choice fixed.

For the three 28-vertex positions the verifier rebuilds every point from Section 7, enumerates cycles in the ten-site starting sphere by paths and checks the contracted exclusion of Theorem 6.1. Exactly one of 20,475 determinants vanishes at the middle position. The two successive flips use the order in (5) and give 49 cells including the host cells. On the positive side of the parameter a single round of three flips gives 50 cells.

| Motion parameter | Successful single-round minimum | Minimum total flips | Minimum rounds |
| ---: | ---: | ---: | ---: |
| $-1$ | Impossible | 2 | 2 |
| $0$ | Impossible | 2 | 2 |
| $1$ | 3 | 2 | 1 |

The motion gives six certificates in total when combined with the two 13-vertex cases. The negative tests concern restricted families of moves, and every displayed polytope has a verified traversal.

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem, directed the investigation and specified the verification requirements. OpenAI Codex contributed the mathematical arguments, computations, Lean proofs, manuscript and internal review.
