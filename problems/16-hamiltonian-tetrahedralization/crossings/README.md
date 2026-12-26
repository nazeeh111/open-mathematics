# Prescribing a crossing in a triangulated disk

[Preprint](../disk-crossings.pdf) · [LaTeX](../disk-crossings.tex) · [Self-contained arXiv source](../disk-crossings-arxiv.tar.gz) · [Lean scope](../lean/README.md#crossings-in-a-disk)

A **linkage** uses a simple path of triangles for each matched pair of sides. No two paths share a triangle. A linkage may miss triangles. A **spanning system** of paths in a tetrahedralization must visit every tetrahedron once. The example in Section 7 separates the two requirements, even if all tetrahedra inside the prescribed region may be changed.

## Replay

Use Python 3.10 or newer with assertions enabled. Keep the project's [homogeneous geometry checker](../attachments/check.py) in its original location. Only the standard library is required. Run in this directory.

```sh
python3 -B test_disk.py 7
python3 -B tiles.py
python3 -B ten.py
python3 -B census.py
```

The mathematical proof of Theorem 7.1 uses determinant and corner tests and a displayed cycle. The independent census is supplementary. None of the programs use a floating-point tolerance.

## A prescribed crossing

In [disk.py](disk.py) supply consistently oriented triangles with integer labels and a noncrossing matching of distinct rim sides. Each side is a sorted pair. A successful answer is a list of paths of zero-based triangle indices, in matching order.

```python
from disk import Disk, Puncture

d = Disk([(0, 1, 4), (1, 2, 4), (2, 3, 4), (3, 0, 4)], [((0, 1), (2, 3))])
assert set(d.status().values()) == {"optional"}
assert d.route(closed=[(1, 4)]) == [[0, 3, 2]]
hole = Puncture(d, (1, 4))
runs = hole.via(0)
assert runs == [[0, 1, 2]]
assert hole.approach(runs) == (1, 4)
```

- `feasible` and `route` test the boundary metric and extend the labels. A closed side has cost zero. Closing it forbids its use by an arc.
- `split` cuts a feasible request into independent requests along chords and tight paths. `status` classifies every interior side. The classification concerns one side at a time.
- `Puncture(d,e).via(j)` opens the side `e`, lifts the matching to the tree with a translated line and returns a linkage crossing `e` on pair `j`, or `None`. A successful result supplies a primal approach from the rim. Successive steps of the approach may belong to different pairs.

[test_disk.py](test_disk.py) generates triangulated disks by flips, identifying isomorphic copies via a directed boundary side in both orientations. It tries all partial noncrossing matchings on the rim of each disk generated. Its comparison search enumerates disjoint paths directly from shared triangle labels. It checks feasibility, all three side classes, avoidance, the specified pair at each side, and each step of a returned approach. The following counts are test coverage.

| Maximum sites | Disks | Feasible requests | Infeasible requests | Linkages | Pair and side tests | Successful tests |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 86 | 1,384 | 563 | 3,475 | 11,635 | 6,108 |

There are 188 strict nonempty requests in this run. Of the 8,829 side classifications in feasible requests, 1,724 are forced, 4,366 optional and 2,739 unused.

## Exact geometry

[tiles.py](tiles.py) implements Theorem 6.1 given a projected disk of far facets on the original extreme vertices, a convex tile partition and a choice of at most one interior crossing per final marked piece. The test returns no construction if these choices do not suffice. A missed triangle can be added by a strictly positive flip or a planar change of diagonal. The generated strips have 1, 2, 3, 7 and 13 panels. With $k$ panels and $f$ flat quadrilateral panels there are $5k-3f$ cells. Each run constructs the longitudinal path and all the transverse paths and compares the two cell sets. A square pyramid tests a flat change of diagonal.

For the ten vertices in Section 7, [ten.py](ten.py) checks all 210 determinant signs for nonvanishing, the supporting planes, the six visibility tests and the 17-cell cycle. The local cone has 12 interior sides, all individually optional under the matching `01/23/45`. Exactly 15 of the 36 choices of a side and a particular pair work. The program checks all 15 matchings on the six ports for coverage of this cone. It also checks which exterior matchings can make a cycle with one of the three successful matchings.

[solid.py](solid.py) checks finished meshes from both geometric examples. It tests extremality by intersecting sets of labels on supporting planes, and checks every pair of tetrahedra for compatibility, using [Geometry](../attachments/check.py). The fallback test checks minimal affine dependencies of size four and five, so a coplanar quadrilateral cannot silently carry conflicting diagonals. It compares exact volume with the cone sum on the boundary. The boundary checks include opposite signs at interior triangles and the correct triangle count in each polygonal facet.

## Searching every mesh on the ten vertices

[census.py](census.py) starts afresh with the nine rational triples and the origin. It clears denominators and constructs the full list of supporting faces and forbidden pairs from the affine circuits. Each branch chooses a currently unpaired face by a deterministic rule and tries each compatible owner. Compatibility prevents another cell on an already occupied side. In a given completion the next owner is unique, so no mesh can occur twice. A complete list pairs all interior faces, covers all boundary faces and passes an exact volume check. The program inspects actual duals, using all three shared labels for adjacency.

| Retained ports | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Meshes | 1,440 | 1,213 | 3,710 | 3,660 | 2,161 | 560 | 63 |
| Meshes admitting a cycle | — | — | — | — | 1,631 | 145 | 0 |

A dash means the cycle test was skipped. The total is 12,807 meshes. In each of the 63 retaining all six ports, the three exterior cells are forced. After removing them, a separate exhaustive search for three paths covering the remainder finds exactly the three matchings of Theorem 7.1, each realized only in the initial cone. Releasing the port on labels `029` permits a Hamiltonian cycle on the full polytope. Deleting one dual edge gives the path asked for by TOPP 29 on these ten points. The exclusion concerns the marked interface.
