# A triangulated inner polygon

[Preprint](../inner-polygon.pdf) · [LaTeX](../inner-polygon.tex) · [Self-contained source archive](../inner-polygon-arxiv.tar.gz)

The result constructs a vertex-only mesh with a Hamiltonian dual cycle in the original coordinates. In general position it suffices that, in the disk projected from one vertex, the inner sites induce a triangulated simple polygon with no sites in its interior and every reflex corner has at least two rim neighbors. Theorem 2.1 allows further attachments, internal coplanarities, polygonal facets and some empty bands. The hypothesis is on one chosen disk. It is not known to hold for an arbitrary polytope.

## Verification

Use Python 3.10 or later with assertions enabled, C++17, and Lean 4.19.0. Run these commands from the problem directory.

```sh
python3 polygon/selection.py
python3 polygon/examples.py
out=$(mktemp -d)
c++ -std=c++17 -O3 polygon/direct.cc -o "$out/direct"
"$out/direct"
cd lean
lean -j 1 -s 40000 -o "$out/PolygonSelection.olean" PolygonSelection.lean
```

[selection.py](selection.py) reads the 79 entries in Table 2 of the paper and compares them with the Lean input. The first calculation checks the six numeric bounds under composition. The second one builds the complete reachable set using counts, recency and literal achievable states without dominance pruning.

| Calculation | Result |
| --- | ---: |
| Legal leaves | 40 |
| Compatible ordered pairs of table rows | 1,214 |
| Internal extensions | 1,988 |
| Final extensions | 2,278 |
| Reachable signatures before compression | 931 |
| Compatible ordered pairs before compression | 197,493 |
| Legal final extensions before compression | 343,771 |
| Profiles before taking minima | 176 |
| Minimal profiles | 79 |

[direct.cc](direct.cc) uses neither recurrence. For all 196 triangulations on three through eight vertices it checks 62,157,250 oriented barrier patterns. At each vertex the most restrictive compatible type is used. A vertex with no assignments permits type N, a single assignment permits a weak type, two boundary assignments permit A, and any other legal double assignment forces R. The test constructs the pieces and tries subsets of eligible sites, counting weak vertices by graph search. This check is finite.

[PolygonSelection.lean](../lean/PolygonSelection.lean) proves the recursive marking theorem for arbitrary legal ordered binary decompositions. It checks the invariant in the kernel, with no native decision procedure or problem-specific axioms. The output of `#print axioms PolygonSelection.complete` lists `propext` and `Quot.sound`. A separate import was tested using the resulting object file. The interpretation of the markings on the polygon, the geometry, the external pairing and attachment theorems and the assembly into a single cycle are proved in writing. This verification does not assert a formal solution of TOPP 29.

[examples.py](examples.py) fixes the four coordinate lists and traversal orders of Section 7. The example with one outer neighbor at a reflex corner uses a quadrilateral facet. The other three use a triangulated hexagon, a flat hexagonal facet, and a tree attached at a selected corner. The checker uses rational affine coordinates, enumerates supporting planes and minimal affine dependences, excludes nonfacial intersections between every pair of cells, checks volumes against the hull and verifies the internal triangles and all closing steps. Both the initial pulls and the final meshes are checked.

| Example | Cells in the cycle | Six times the hull volume |
| --- | ---: | ---: |
| Borrowed triangle | 15 | 319/48 |
| Branching triangle tree | 20 | 1527948/1681 |
| Flat hexagon | 20 | 2047104/1681 |
| Attached tree | 22 | 1395795276/1514581 |

## Rebuilding the paper

The archive contains just the source, with the references and both figures included. A clean build in an empty directory used three passes of pdfLaTeX from TeX Live 2026. Run these commands from the problem directory.

```sh
out=$(mktemp -d)
tar -xzf inner-polygon-arxiv.tar.gz -C "$out"
cmp inner-polygon.tex "$out/inner-polygon.tex"
cd "$out"
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode inner-polygon.tex || exit 1
done
```

The final build had no reported bad boxes, missing characters, unresolved references or LaTeX warnings. The rendered pages were inspected.

## Contributions and review

Nazeeh Abdul-Hadi specified the unrestricted problem, directed the work on prescribed contacts and splice obstructions, and required fixed geometry, polygonal facets, independent checking, a formal verification attempt and a reproducible publication package. OpenAI Codex developed the construction, proof and finite invariant, wrote the software and manuscript, and performed the replays. Separate Codex reviews audited the geometry and the induction. Those reviews contributed the independent closure check, the direct subset test and the suggestion to borrow an adjacent triangle. A further review checked the article and led to an explicit unmodified pairing for the pentagon. These internal reviews are separate from external peer review. The fixed-cone separator count uses the [earlier bouquet argument](../descent/inner-bouquet.md).
