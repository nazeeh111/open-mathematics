# Routing through an edge star

[Paper](../star-routing.pdf) · [LaTeX](../star-routing.tex) · [Self-contained arXiv source](../star-routing-arxiv.tar.gz)

Cone the disk of facets missing a vertex $p$ and consider an interior edge to $x$. The disk edges at $x$ must all be true polytope edges. This can be arranged on polygonal faces by clipping $x$ first. The ports are the triangles at $p$ on successive sides of the link polygon. The filling of this region may change, keeping every port intact.

The guarantees are over **all realizations** of stars with a given cyclic order.

* With the projected center off all link diagonals, a prescribed pair always works if the ports are consecutive or each open arc between them has at most three other ports. Every other pair fails in some general-position example, even if every filling of that star is allowed.
* With alignments allowed the only guaranteed pairs are consecutive pairs and all pairs through four spokes.
* For several passages one can choose a fan on the same rim so that every path partition of the fan lifts with its paired contacts intact. The unique exception is a six-spoke pattern with opposite ears and an aligned middle diagonal in a uniquely triangulated link polygon. All single pairs work there, yet no abstract triangulation on the rim alone suffices for all paired visits.

The proof realizes arbitrary rooted triangulations as uniquely triangulated links. Its single-pair test is exact on that class. On a polygon with several triangulations it applies to the specified family of fillings for a chosen triangulation. These are local results. They do not show that every polytope has a suitable order outside the chosen stars.

## Reproduction

Run from the parent problem directory with Python 3.10 or newer and assertions enabled.

```sh
python3 stars/check.py
python3 stars/spine.py 8
```

[check.py](check.py) uses the homogeneous integer coordinates and whole-polytope cycles in [six.json](six.json) and [seven.json](seven.json). Vertex numbers start at zero. For the local bit masks the actual cone vertex is relabeled to `m+1`. The code reconstructs supporting planes, examines all four-point determinants, checks that every port is internal and confirms each cyclic order in the full cone. It starts with every nondegenerate tetrahedron supported on the local vertices. At each pending triangle it tries all incident cells on the required side, closing or creating other pending faces and recording the remaining volume as a rational number. Any valid filling occurs in this search since it must supply each pending owner. The resulting lists agree exactly with the constructive templates of the paper.

| Input | Candidate tetrahedra | Local fillings | Whole cone cycle |
| --- | ---: | ---: | ---: |
| Six spokes | 69 | 5 | 15 cells |
| Seven spokes | 126 | 7 | 17 cells |

At six spokes the checker verifies all the pairings in the table of fourteen failed lifts. At seven spokes, precisely ports 0 and 2 cannot be joined in one spanning passage. Both whole hulls have the displayed Hamiltonian cycles.

[spine.py](spine.py) generates rooted polygon triangulations, constructs abstract fillings and searches disjoint covering paths through their duals. The independent word test is `word_test`. Through eight spokes the regression compares it with the searches at every root, taking every second port with the first fixed at 0. All cyclic relabelings are included. It also tests the paired visits for the fans supplied by the short ear rules. Six labeled exceptions occur with six spokes. The proof for arbitrary sizes and free ends is in the paper.

## Lean 4 verification

Use Lean 4.19.0. The geometry directory pins mathlib in [lakefile.toml](../lean/geometry/lakefile.toml).

```sh
cd lean
lean -s 40000 StarRoutes.lean
lean -s 40000 StarSpine.lean
cd geometry
lake build StarGeometry
```

* [StarRoutes.lean](../lean/StarRoutes.lean) proves soundness and completeness of the search for its inductive routing relation. The kernel checks all fourteen virtual hexagons and excludes their specified lifts on the five actual cell lists. It also excludes the designated traversal on all seven heptagon lists. The spatial checker compares these exact cell masks with its own output.
* [StarSpine.lean](../lean/StarSpine.lean) proves both sharp universal bounds in the word model for all arc lengths. It includes full binary branches, the leaf lower bound at a fork, and failing words for every remaining length pair.
* [StarGeometry.lean](../lean/geometry/StarGeometry.lean) proves the coordinate inequalities controlling the new ear, the projection from the second pole and the strict segment-triangle intersection used by a forward flip. This file was checked with Lean against a compiled cache of the pinned mathlib revision.

The declarations audited in these three files use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No unfinished proofs or problem-specific axioms are used. The geometric exhaustiveness of the templates, correspondence with the word criterion, fan lift, global assembly and general polytope question lie outside these kernel checks.

## Contributions

Nazeeh Abdul-Hadi selected the universal problem, specified the original-vertex and face-adjacency constraints, and required exact geometry, marked seam analysis and exclusion across every admissible filling for a negative result. OpenAI Codex developed the rooted-tree construction, proofs and examples, implemented the verifiers and prepared the manuscript. The computational and proof checks are internal checks. No journal or arXiv submission is claimed.
