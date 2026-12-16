# Pendant cycles and marked attachments

[Article](../pendant-cycles.pdf) · [LaTeX](../pendant-cycles.tex) · [Submission archive](../pendant-cycles-arxiv.tar.gz)

At one vertex of a convex three-polytope, take the induced edge graph on the vertices with no facet in common with it. Theorem 1.1 permits a forest with any number of pendant polygonal cycles. Each meets the original forest in one vertex and otherwise uses new vertices. Theorem 6.1 attaches the corresponding individual pieces at full triangular sections of a traversed body, keeping the actual pair of used contacts. The unrestricted question in [TOPP 29](https://topp.openproblem.net/p29) remains open here.

## Exact examples

Run these commands in this directory with Python 3.10 or newer and assertions enabled. Both scripts use only the standard library.

```sh
python3 examples.py
python3 audit.py
```

[examples.py](examples.py) reconstructs [examples.json](examples.json) and checks it byte for byte. Each example gives homogeneous coordinates, the facets, the inner vertex set, the order of the cells, and two contact triangles for a path or an empty list for a cycle. Divide the first three coordinates by the sum of the last two to obtain ordinary affine coordinates. Vertex names are case sensitive. Letters inside a cell record its unordered vertex set. Use `--write` only to regenerate the JSON.

[audit.py](audit.py) reads the JSON independently. It computes the supporting polygons and true edges, checks vertex extremality and the induced inner graph, and enumerates the affine circuits of sizes four and five. A separation of the positive and negative parts between two cells would witness an improper intersection. It also compares total volume with a triangulation of the hull boundary, checks every triangle incidence, and verifies the order, closures and end contacts. The last three examples have the same section and end labels. The checker removes the host apex and verifies visibility and the exact set of flat supports.

| Examples | Cells | What is tested |
| --- | ---: | --- |
| Aligned triangle | 7 | Two full columns |
| Two diagonals, flat facet at p, flat facet at x | 9 each | The three changes of parity |
| Quadrilateral | 11 | Two disjoint ear repairs |
| Pentagon | 14 | Alignment at both ends and two lower contacts |
| Ordinary, partly flat and fully flat joins | 9, 10, 10 | Two specified end contacts across the same section |

There are 88 cells and 85 consecutive pairs, including six closing pairs. These examples test the constructions. The general arguments are in the paper.

## Formal verification

From the sibling [Lean directory](../lean/) with the pinned Lean toolchains and mathlib dependencies installed, run

```sh
lean -j 1 -s 40000 RimLadders.lean
cd geometry
lake env lean -j 1 -s 40000 RimAngles.lean
```

[RimLadders](../lean/RimLadders.lean) proves coverage without repetition, adjacency and the final row for every length of the two-row traversal. It also proves the parity statements for paired odd bands and shortening. [RimAngles](../lean/geometry/RimAngles.lean) proves the real coordinate inequalities used for choosing a corner, recognizing an ear, treating the quadrilateral and extending the last flat run. The checks use no placeholders or additional axioms. The spatial interpretation, mesh replacements and assembly are written proofs. The finite examples are checked separately in Python.

## Contributions and review

Nazeeh Abdul-Hadi selected the problem and directed the investigation, including the fixed-geometry requirement, polygonal facets, marked end contacts, exact replay and independent review. OpenAI Codex developed the constructions, proofs, examples and Lean code and drafted the manuscript. Separate internal reviews examined the local geometry, attachment cases, polygonal extension and complete paper. These checks do not constitute external peer review.
