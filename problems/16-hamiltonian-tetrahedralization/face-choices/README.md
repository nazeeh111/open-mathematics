# Choosing contacts for Hamiltonian tetrahedralizations by coloring a plane graph

[Paper](../face-choices.pdf) · [LaTeX and sign certificate](../face-choices.tex)

For a convex three-polytope, cone the surface opposite one vertex and group its triangles into patches. The paper permits arbitrarily many hexagonal patches with two adjacent interior vertices of degree five. Under the hypotheses of Theorem 1.2, including a polyhedral graph of even patch boundaries and a quadrilateral opening, any two distinct sides of the opening can be the end contacts of a Hamiltonian path. Theorem 6.1 treats some odd faces. Corollary 6.2 gives a marked insertion at a triangular section.

**This is a sufficient condition.** The exact coordinates matter. On each split hexagon the nine spokes must be true polytope edges. The local projection condition is in Definition 1.1 and its relaxation follows Lemma 5.1. Section 6 gives a counting obstruction on an icosahedron for this method. TOPP 29 remains open.

## Reproduce the checks

Run from this directory with Python 3.10 or later. Both programs use only the standard library and assertions must be enabled. Keep `../face-choices.tex` in place. The checker reads Table 1 directly from the manuscript.

```sh
python3 -B verify.py
python3 -B example.py
python3 -B example.py --orders
```

The last command also prints all six orders, one tetrahedron per line, in the vertex numbering of Section 7. The vertex numbered 34 is the apex. None of the commands modifies the input files.

## What the checks establish

* **Lemma 4.3.** For polygons with five through nine corners, the program takes every eligible set of contacts up to rotation and reflection. For every exterior matching it finds a compatible partition into paths in two copies of the triangle dual of a suitable triangulation, joined at corresponding triangles. The numbers of exterior matchings tested are 2, 12, 15, 88 and 139.
* **Lemma 5.1.** The 29 rows in the paper expand by symmetry to 104 distinct lists of strict signs on projected triples. The coverage check branches on the 56 signs, propagating the displayed geometry conditions and the negations of all successful lists. Its 1,145 search nodes leave no uncovered assignment. For each list the checker uses only the certified orientations to explore up to five local changes. The 974 mesh visits include 298 distinct cell lists. The program tests the printed requests on every nonconstant binary coloring and every exterior matching of the active ports. When searching again with preference for side triples, it finds 88 such requests and 16 requests on crossing pairs.
* **Section 7.** The integer example has 35 vertices, 43 facets and 23 quadrilateral facets. The construction checks six colorings and builds complete paths through five orders of 63 cells and one of 64. For each order it checks the two prescribed end contacts, all triangular adjacencies, nonzero determinants, the vertex set and the sum of absolute determinants, 295,868,456. For proper intersections it enumerates the positive and negative supports of all 985 coplanar and 297,241 spatial affine circuits. This final geometric check works directly on the coordinates and cell lists.

A list of failed local tests is relative to the fillings tried. It does not exclude other fillings. The graph theorem, geometric validity of the moves, sufficiency of the orientation conditions for this verification, and the gluing argument are proved in the paper. These scripts do not constitute a Lean formalization.

## Contributions

Nazeeh Abdul-Hadi developed the research framework, chose the problem, directed the investigation and set requirements for exact geometry, verification and publication. OpenAI Codex developed the arguments, programs and manuscript and carried out internal checks.
