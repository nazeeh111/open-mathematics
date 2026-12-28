# Hamiltonian tetrahedralizations across realizations

[Preprint](../realization-covers.pdf) · [LaTeX](../realization-covers.tex) · [Submission package](../realization-covers-arxiv.tar.gz) · [Formal proof](../lean/geometry/RealizationCover.lean)

**Can we pick the tetrahedra before seeing the coordinates?** Suppose we know which vertices lie on each face. We want to divide the solid into tetrahedra using just these vertices, then visit each tetrahedron once, crossing a shared triangle at every step. In the examples here every placement of the vertices has a solution, yet no one choice of tetrahedra works for all placements.

Imagine writing down several candidate lists of tetrahedra in advance. When the coordinates are revealed, at least one list must work. The **cover number** is the fewest lists needed. On the families in this paper it grows exponentially with the number of vertices. This counts the possible answers an algorithm must be able to give. It leaves open whether every convex three-polytope has even one answer, the question in [TOPP 29](https://topp.openproblem.net/p29).

On a five-connected simplicial boundary, four vertices can be made coplanar precisely when they induce no triangle and no vertex has three neighbors among them. Both signs of such a four-set occur in general position. The earlier [reconstruction theorem](../reconstruction.pdf) treats meshes in which every cell has a boundary triangle and those with prescribed interior cells. Here the oriented cells whose signs can vary determine the mesh if there is at least one. The only cell sets valid throughout the realization space are pulls.

## Reproduce the checks

Use a checkout with the [earlier example and its dependencies](../pentagons/README.md). Run from this directory with Python 3.10 or newer, standard library and assertions enabled. These commands leave the distributed data unchanged.

```sh
python3 -B ../pentagons/patch.py
python3 -B ../pentagons/audit.py
python3 -B flat.py
python3 -B sections.py
python3 -B product.py
```

The [patch check](../pentagons/patch.py) recovers the 41-triangle disk and all 51 route certificates. The underlying graph is from [Brendan D. McKay's collection](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [data attribution](../pentagons/README.md#the-disk) for transformations and record numbers. The [original spatial audit](../pentagons/audit.py) verifies the 1,601-vertex hull, its 3,198 strict triangular facets, 77 disjoint flips and 3,270-cell Hamiltonian cycle in [k26.json](../pentagons/k26.json). The new tests reuse that exact hull and order.

### Plane sections

[flat.py](flat.py) constructs the capped octagonal antiprism from the paper. It chooses signs, a circular rim and interior abscissae with both lower and higher neighbors. It balances integer flows, solves a rational equilibrium system for the second coordinates, and integrates affine functions before lifting. The default checks its entire output against [sections.json](sections.json). Use `python3 -B flat.py --write` only to regenerate it.

[sections.py](sections.py) independently constructs the graph and facets from incidences. It tests deletion of every four vertices, generates the symmetry group, checks positive denominators and supporting planes, verifies the designated coplanarities and checks orbit coverage and disjointness. For each four-set representative it verifies two exact perturbations with opposite signs, preserving every facet orientation and avoiding every coplanarity. [predicates.py](predicates.py) implements signed determinants on homogeneous integer rows. Each row `[X,Y,Z,W]` denotes `(X/W,Y/W,Z/W)` with W positive.

| Test | Count |
| --- | ---: |
| All four-sets | 3,060 |
| Variable four-sets | 2,596 |
| Fixed four-sets | 464 |
| Independent five-sets | 20 |
| Representatives of the variable four-sets and independent five-sets together | 105 |

### Product and full assembly

[product.py](product.py) first tests the determinant comparison on all eight words from two realizations at each of three octahedral attachments. It tests 5,160 injective collapses including 1,440 with only one private vertex and one exterior vertex. There are 18,768 replacement tests. Of these, 432 use two exterior labels whose limiting points coincide. For 18 distinct pairs of a block and a four-set the sign factor varies with the index at another block.

The two larger tests place two copies of the [five-connected piece](../five-connected.pdf) on a chain of nine tetrahedra. They use the facet with local vertices 10, 6, 15. Its two cycle sides share 10, which is mapped to the first site of the host seam. The host sides share the second site. The test checks the seam triangle and its whole neighborhood, apex and contact faces, strict crossings at the two seams, positive placements, support inequalities, correct facet subdivisions, all cell orientations, uniqueness, opposite incidences on every shared triangle and each consecutive contact of the path. The nonsimplicial example attaches two projective images of square pyramids. Their bases are quadrilateral facets. Projective placement need not preserve right angles or lengths.

| Vertices | Facets | Quadrilaterals | Cells | SHA-256 of the ordered mesh |
| ---: | ---: | ---: | ---: | --- |
| 3,208 | 6,412 | 0 | 6,551 | `e1b0f87aa7f25ae610c8eb3043225aa021f86429a727b317d12604c1ac9d8b55` |
| 3,212 | 6,418 | 2 | 6,559 | `343b1f2657f9208b981525b23c073467be18a44465c82827881464ef06d5b76f` |

Run both earlier checks first. The program uses the verified input, projective images of whole convex pieces and local replacements on disjoint sets of input cells. It does not search all meshes or test every pair of final cells separately. For outside support it bounds all inverse coordinates at once. The proof of convex attachment and the preservation of all face-to-face contacts are in the paper.

To check the finished meshes separately, export into a new directory and run the standalone verifier. The last command does more than 41 million exact plane tests. Allow time for the large integer products.

```sh
mkdir orders
python3 -B product.py --export orders
python3 -B verify_order.py orders/triangles.json orders/quadrilaterals.json
```

This creates `triangles.json` and `quadrilaterals.json` and refuses to overwrite an existing output. The hashes in the table refer to these exact bytes. In each file `points` contains homogeneous rows and `path` lists four-element sets in traversal order with zero-based indices. The hashes are reproducibility checks, separate from the mathematical proof.

[verify_order.py](verify_order.py) reads only the coordinates and the proposed traversal. It imports no construction code. It checks distinct sites and cells, positive volumes, every consecutive triangular contact, opposite sides at each internal triangle and every vertex against every boundary plane. Each label is extreme because it lies on a strictly supported triangle. For a plane with four sites the verifier checks the two triangles use a common diagonal and lie on opposite sides of it. The number of boundary triangles is twice the number of vertices minus four, so they exhaust the hull. The signed boundary argument in the paper proves coverage, disjoint interiors and the face-to-face condition, even with internal coplanarities. This verifier is tailored to the samples. It requires facets of size three or four and a triangular facet through each vertex.

## Lean and typesetting

[RealizationCover.lean](../lean/geometry/RealizationCover.lean) proves the counting lemma for arbitrary finite alphabets and finite coordinate sets. It also proves the resulting integer lower bound on any cover satisfying the stated local restrictions. [The downstream test](../lean/geometry/RealizationCoverCheck.lean) checks a two-letter parity cover, rejects the full set of words as a restricted family and uses the sharp bound for a single letter. The counting proof does not assume a geometric lower bound or import the examples. See [the Lean notes](../lean/README.md#realization-covers) for the assumptions and commands. The geometrical bridge to those hypotheses and the general tetrahedralization results are written proofs.

The submission archive contains a single amsart source with its diagram, proofs and references. Extract into an empty directory and run `pdflatex -halt-on-error realization-covers.tex` three times.

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, computations, formal proof and manuscript. The project reviews are internal, without a claim of external peer review.
