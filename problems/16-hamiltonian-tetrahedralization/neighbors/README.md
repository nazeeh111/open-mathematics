# Spanning paths through cones on disks with two interior vertices

[Preprint](../neighboring-stars.pdf) · [LaTeX](../neighboring-stars.tex) · [Self-contained arXiv package](../neighboring-stars-arxiv.tar.gz)

For exactly two interior sites with true spokes, an admissible triangulation of the rim is guaranteed through five boundary vertices. It is guaranteed through six if no four vertices are coplanar. For every rim length from six onward a single coplanar quadruple can prevent every rim triangulation from working. The examples have all ports internal and the full pull has a Hamiltonian path.

In the degree-five case the two stars share two cells. Their rim has six distinct vertices and every spoke at the two sites is a true polytope edge. Other facets may be polygons. A single abstract triangulation of the rim preserves **all** requests in general position and under the weaker tests in Theorem 1.2. Each request consists of disjoint visits that together cover the disk. The prescribed ends, including two on a singleton, must belong to their designated lateral faces. The actual filling may depend on the request. An abstract disk with one interior vertex always suffices.

One coplanar quadruple can obstruct all 14 abstract triangulations. For each, one of three requests fails on **all 18 fillings** of the eight-cell region. The nine-vertex hull has an 11-cell Hamiltonian cone cycle. Adding a tenth vertex makes every port internal and the full cone still has a Hamiltonian path. Neither example excludes whole-polytope existence.

The insertion theorem in Section 6 allows several strings of omitted cells to use the same visited cell. It requires the stated sequence of projected strict crossings and true spokes. It leaves the problem of obtaining a suitable order of visits on an arbitrary polytope.

## Exact replay

From the parent problem directory run with Python 3.10 or newer and assertions enabled.

```sh
python3 neighbors/routes.py
python3 neighbors/example.py
python3 neighbors/audit.py
python3 neighbors/family.py --rim 18 --trees 11
python3 neighbors/insertion.py
```

The first two programs regenerate their text files in memory and compare them byte for byte. Pass `--emit` to write them. They have no nonstandard dependencies.

[orders.txt](orders.txt) contains 55 blocks and 908 explicit path systems. Labels 6 and 7 are the two sites and 8 is the pole. An abstract triangle is written as a cell with the pole appended. The header gives the case and virtual cells. Each indented line gives the request, a zero-based index into the choices for that case, then the path orders. A slash separates visits. The star symbol denotes a free end. A port number is the index of a cyclic side starting with side 01. The final side is 30 for a quadrilateral, 40 for a pentagon and 50 for a hexagon.

* `P1,P2` use the fan at 0 of a five-sector star. The choices are the original ring, the trim at 0 and the full columns for the indicated diagonal (24 or 13).
* `Dij` uses disjoint trims. The choices are the original cone, either trim in site order, either abstract fan in site order, and both trims. The lifted fan orders use the pentagon calculation.
* `Cij` uses the original cone, the ring obtained by substituting at the shared edge, then nine possibilities after the shared flip. For each quadrilateral the order is unchanged, trimmed, or trimmed with the three-sector axis removed. The second quadrilateral varies fastest.
* Blocks 33 through 39 use the first five choices in the disjoint-trim rule at tips 3 and 3. In `L,R` the extra choices are the indicated two moves and their extension by one more flip. In `S` two extra choices supply the missing visits for strict positive orientation of 617. In `A4,A5,A0,A6` the first extra choice uses the flat switch on 17. The last uses the indicated trim after trimming at 3 in the star of 7.
* The 16 `Q` blocks handle the four-sector site. `Q4` uses the unchanged cone. `Q5t` and `Q5d` test a trim and full columns respectively as alternatives to that cone. `Q5f` uses the fan at the indicated tip. `Q6t` uses the original cone, one trim, the virtual diagonal 02 at the four-sector site, or both. `Q6s` adds two choices to the original, the single trim at 72 and the two successive trims starting there. `Q6d` uses the original or the columns on 02 followed by the trim at 72.

[routes.py](routes.py) enumerates subsets of each abstract tree's edges and completes the ends to as many distinct incident ports as possible. Forgetting contacts covers arbitrary free ends. A separate path search generates the orders, then explicit checks compare all cells and contacts.

[example.py](example.py) contains both rational inputs in homogeneous integer coordinates. It recomputes the supporting triangles, flat quadruples, port incidences and whole-cone orders. Starting from all 125 nonzero candidate tetrahedra on the nine local labels, it branches over oriented triangle owners and obtains [fillings.txt](fillings.txt). It checks pairs against all 122 signed circuits up to sign and compares rational volumes. The counts by size are 1, 8, 7 and 2 for 8 through 11 cells. Among the 50 nonempty noncrossing matchings, exactly nine fail. The requests `04`, `04/12` and `04/23` suffice to exclude every abstract triangulation. No general-position substitution is used.

[audit.py](audit.py) checks the 14 printed triangulations and 12 path orders in the degree-five argument. Using the same menu of local changes it independently generates all 11,604 requests across the 55 cases by permutations and cuts and tests disjoint unions of path vertex sets. In 2,195 cases at least two visits have both ends free.

[family.py](family.py) constructs a rational hull for every requested rim length starting at six. It checks all determinants, old and new support conditions, the projected visibility obstruction to any other filling of an added ear, all ports and the full path. With `--print-data` it prints homogeneous integer rows and the tetrahedra in order for the final length. The `--trees` option constructs an excluded request on every abstract triangulation up to the indicated bound. The all-length argument is in the paper.

[insertion.py](insertion.py) implements the independent review's exact fixtures. It checks 126 ways to insert one to three strings at a cell with lengths through 64, and degree-three insertions at rim sizes 3 through 9 where the side 01 is a diagonal of a true quadrilateral facet. It checks the supporting faces and compares oriented boundaries and volumes of the old and new cells.

## Lean 4

Use Lean 4.19.0. The commands start in the parent problem directory.

```sh
cd lean
lean -s 40000 NeighborRoutes.lean
lean -s 40000 SectorExtension.lean
out=$(mktemp -d)
lean -s 40000 -o "$out/StarRoutes.olean" StarRoutes.lean
LEAN_PATH="$out" lean -s 40000 NeighborExclusion.lean
cd geometry
lake build NeighborGeometry
```

* [NeighborRoutes.lean](../lean/NeighborRoutes.lean) reads the orders into a closed term. It generates the triangulations, choices of moves and completed requests, and checks coverage, incidence and path order in the kernel.
* [NeighborExclusion.lean](../lean/NeighborExclusion.lean) computes the signs, supports, full cone orders, oriented slot census and three exclusions in the kernel. It uses the soundness and completeness theorems for the inductive routing relation of [StarRoutes.lean](../lean/StarRoutes.lean). The recursion depth guard would return an empty row of cells. The kernel excludes such a row.
* [NeighborGeometry.lean](../lean/geometry/NeighborGeometry.lean) proves the sign implications at the two competing trims over the reals, from the eight strict triangle orientations and the selected spoke tests. It includes the alternatives at equality, an aligned-ray test and the projection inequalities for the family. It was checked against compiled modules of the pinned mathlib revision.
* [SectorExtension.lean](../lean/SectorExtension.lean) proves the index permutation, labels, common faces, contacts and free-end inequality for arbitrary positive string length.

The audited declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no unfinished proofs or added axioms. Geometric interpretation of the moves, correspondence with actual fillings, completeness of the signed search, sufficiency of maximal requests and assembly are paper proofs. The circuit and volume tests are in Python. No formal proof of the universal TOPP 29 claim is asserted.

## Contributions

Nazeeh Abdul-Hadi selected the universal vertex-only problem, specified the marked seam and exact geometry requirements, and required independent audit, replay and documentation of verification scope. OpenAI Codex developed the constructions, proof, computational examples, Lean files and manuscript. A fresh internal proof review supplied the tenth vertex, the three-request tree argument and independent geometric test cases. This is an internal verification record, with no claim of external peer review or arXiv submission.
