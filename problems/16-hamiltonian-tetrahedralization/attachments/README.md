# Retaining tetrahedra along a polygonal facet

[Preprint](../polygonal-stars.pdf) · [LaTeX](../polygonal-stars.tex) · [Self-contained archive](../polygonal-stars-arxiv.tar.gz) · [Formal scope](../lean/README.md#polygonal-facets-and-retained-sections)

A mesh uses the original vertices of a convex three-polytope. Two cells are adjacent across a full common triangle. The loss relative to an old mesh is the number of its tetrahedra absent in a new one. No bound is imposed on the number of new tetrahedra.

## Optimal loss

Theorem 1.1 starts with a polygonal facet, an outer polygon obtained by cutting off ears of that facet, and pieces with two triangular interfaces at those ears. A piece costs zero when its given mesh has a traversal between the interface owners. For each other piece a spanning cycle and the stated strictly convex projected attachment are required. The removed cell can use its base as one of its two cycle incidences.

In the triangle tree of the outer polygon, add one leaf for each attached piece. The cost of a leaf is added to its unit weight. A triangle node has weight one in degrees one and two and weight zero in degree three. Let $W$ be the largest weight of a path between leaves. If $A$ is the number of old tetrahedra on the polygonal facet plus the sum of the costs, the optimum loss is $A-W$ for a Hamiltonian path and $A$ for a Hamiltonian cycle. Any retained section separates the path endpoints. This bounds the total possible savings even if every other section disappears. The proof constructs matching upper bounds by joining all visits on each branch at once.

In the family of Section 7, $J=3$ gives strict turns and $J=4$ gives exact alignments. The last two rows check cycle existence in cases outside the strict loss theorem. Each entry below gives the cell count followed by the loss in parentheses.

| Input | Vertices | Initial cells | $W$ | Path | Cycle |
|---|---:|---:|---:|---:|---:|
| [3 blocks](chain-333.json) | 31 | 37 | 7 | 39 (3) | 46 (10) |
| [5 blocks](balanced-33333.json) | 51 | 63 | 7 | 69 (11) | 80 (18) |
| [8 blocks](balanced-33333333.json) | 81 | 102 | 7 | 116 (23) | 131 (30) |
| [11 blocks](chain-33333333333.json) | 111 | 141 | 15 | 159 (27) | 182 (42) |
| [6 aligned blocks](balanced-444444.json) | 61 | 76 | — | — | 96 (24) |
| [7 mixed blocks](chain-4434344.json) | 71 | 89 | — | — | 114 (26) |

Each vertex is a homogeneous integer row. Divide the first three entries by the positive fourth. A label starts with a letter or the index 1 to 5 of the corresponding rim site, followed by the block number starting at zero. The common vertex is `p`. Each four-element row in `old`, `path` or `cycle` is one tetrahedron. In the last two lists the order is part of the certificate.

## Replay

Use Python 3.10 or newer with assertions enabled in this directory. The checks work on the supplied data without rerunning the first command.

```sh
python3 -B make.py
python3 -B check.py
python3 -B local.py
python3 -B stress.py
```

- [make.py](make.py) regenerates the six files. It traces the paths before choosing the triangulation on the lower copy of the polygon.
- [check.py](check.py) reads the certificates independently. It checks the coordinate formula, extreme vertices and supporting planes, exact volumes, signed face incidences and all pairwise intersections. A separating plane resolves simple pairs. The other pairs are tested for intersecting disjoint faces by signed affine circuits, including coplanar four-sets. It also checks the original pieces, computes the weighted diameter by a separate tree recursion, and compares the orders and actual losses with the theorem.
- [local.py](local.py) enumerates all fillings of two seven-vertex regions, starting with both diagonals of the quadrilateral. It keeps the two exterior cells in the first example. At each open face it tries every compatible remaining tetrahedron and toggles the four faces of the added cell. Every legal completion contains an owner of the chosen open face. Once no face is open the full mesh is checked geometrically. Prescribed external links are subdivided once each to force their use in a spanning cycle.

[stress.py](stress.py) tests all 14 hexagon and 132 octagon triangulations of the central polygon for three and four blocks. It also exercises all 56 choices of strict and aligned geometry on three through five blocks and checks that corrupt orders, a wrong coordinate and a flat cell are rejected.

The four-sector example has seven fillings. Among 25 requests exactly two fail. They are the pair $pbc,pda$ alone and the same pair together with the pair $pcz,pzd$. The code also verifies a seven-cell traversal on the **whole polytope**. In two further examples, one strictly convex and one aligned, a fixed lower diagonal blocks the circuit while the other succeeds.

For two tips coplanar with both gap lines the prescribed six contacts fail on all 18 fillings. Changing one tip height gives 26 fillings and two successes. On a nonagon with three attachments, all 108 tests of the unused-side lemma succeed, including cases with marks on the base faces. These latter tests are constructive. They do not require enumerating all fillings.

## Verification boundary

The geometric proofs are independent of these computations. The [Lean files](../lean/README.md#polygonal-facets-and-retained-sections) cover the section argument on real meshes, the geometric inequalities for an exchange, and a necessary incidence model for the two local exclusions. The general joining theorem and its loss formula are written proofs. [TOPP 29](https://topp.openproblem.net/p29) remains open in general.

Nazeeh Abdul-Hadi selected the problem, specified the original-vertex and exact-facet requirements and directed the work on insertion, contact data and independent verification. OpenAI Codex developed the arguments, examples, code, formal proofs and manuscript. Fresh-context Codex reviews were internal checks. No external peer review or arXiv submission is claimed.
