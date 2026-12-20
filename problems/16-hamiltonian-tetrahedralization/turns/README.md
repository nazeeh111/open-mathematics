# Prescribing turns and gluing across a triangular section

[Preprint](../two-turns.pdf) · [LaTeX](../two-turns.tex) · [Single-source submission archive](../two-turns-arxiv.tar.gz) · [Lean verification scope](../lean/README.md#two-prescribed-turns)

Theorem 1.1 concerns a face of a cubic bipartite polyhedral graph. A Hamiltonian cycle can omit two rim edges in one alternating class, or a rim edge and a disjoint spoke. For two spokes the four-cycle obstruction in the dual is necessary and sufficient. Here a spoke is an edge leaving the face. The proof uses the paired-state method of OpenAI and Li and the prescribed path theorem of Gorsky, Steiner and Wiederrecht. The rim-edge assertion establishes the property studied by Florek as $H^{--}$ without his extra restrictions on large faces.

Theorem 1.4 gives a contact test for a triangulated hexagon with every degree even, when the two unused sides are nonconsecutive. If both sides cut off by a chord are used, pair them together. At most one such chord may cut off two used sides. These conditions suffice for every noncrossing pairing. In the sphere obtained by adding a ring of six triangles around any such even disk, each ring triangle can be traversed in any of its three turns.

Theorem 7.1 uses this freedom to replace **an internal visit** in a given host mesh at a whole triangular section bounded by true polytope edges. It preserves both specified neighboring triangular faces. The second piece can have polygonal facets. Theorem 7.2 gives a connected construction using many disks on the boundary. Neither theorem assumes general position. The obstruction concerns a prescribed pairing and leaves the general question of [TOPP 29](https://topp.openproblem.net/p29) open.

## Reproducing the computations

Run in this directory with Python 3.10 or later and assertions enabled. These checks use only the standard library and do not modify the saved examples.

```sh
python3 -B graphs.py
python3 -B routes.py
python3 -B generate.py
python3 -B check.py
```

* [graphs.py](graphs.py) enumerates perfect matchings directly and keeps those whose complements are single cycles. It reconstructs every facial cycle, checks the three prescriptions and the two inclusion assertions, and tests the four-cycle criterion in both directions. There are 78 labeled inputs, including iterated gluings along three-edge cuts, and 2,418 Hamiltonian cycles counted over the inputs. Of 1,981 excluded spoke pairs, 531 occur on facial cycles longer than four.
* [routes.py](routes.py) constructs one disk per chord set. It checks every vertex link, the entire rim and all degrees. Enumerating the single unused side at each triangle gives 234 feasible prescriptions and 90 exclusions out of 324. It also checks all 108 substitutions on the surrounding rings. A separate suspension example fails both pairings when two consecutive sides are omitted.
* [generate.py](generate.py) constructs the six integer-coordinate examples and compares the exact bytes with [seams.json](seams.json). Only the optional `--emit` flag replaces the file. The first family reuses the coordinates and disk of [h1q.json](../hexagon/h1q.json). The second has two opposite chords and is given explicitly in Section 8. For each of the three demands the host has two cells outside its central tetrahedron. Choosing a different demand changes the stacked tips and hence the final polytope.
* [check.py](check.py) reads only the saved examples. It reconstructs the hulls, checks the section and the two exact transition faces, and tests all pairs of cells by signed affine circuits. It also compares the boundary triangles, volumes and orders. All six resulting polytopes have one quadrilateral facet. The three paths on 16 vertices have 23 cells each and the three paths on 11 vertices have 13 cells each. A changed contact and a changed order are rejected.

Labels in each record are zero based. The last three points are the owner tip $q$ and the two exterior tips. The ring apex precedes them. The cycle indexes the disk triangles followed by the six ring triangles in rim order. The field `omitted` specifies the missing adjacency at the first ring triangle. The field `host` lists the initial three-cell path and `path` lists the tetrahedra of the final polytope in traversal order. No extra point is used.

### Optional graph census

The [C++17 checker](census.cpp) reads the ASCII format of [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/). It expects simple four-connected Eulerian plane triangulations, with 6 through 23 sites. With plantri on the search path, run

```sh
td="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror census.cpp -o "$td/turns-census"
for n in $(seq 6 23)
do
  plantri -bc4a "$n"
done | "$td/turns-census"
```

The search extends two induced forests one site at a time and checks a new witness by tracing the entire dual cycle. It reuses verified colorings, with either shade at the center, for later prescriptions. Different choices of center count separately. Opposite spokes on a square are excluded by the theorem. The run checks 21,122,264 rim pairs, 84,489,056 mixed pairs and 48,794,929 spoke pairs, totaling 154,406,249 prescriptions on 168,733 inputs. With the upper limit changed to 18, the counts are 67,216, 268,864 and 155,471, for 491,551 prescriptions on 764 inputs. These finite tests are separate from the proof for unbounded orders.

### Formal checks and preprint

The [Lean notes](../lean/README.md#two-prescribed-turns) give direct build and import commands and separate the formal results from the written arguments. To rebuild the paper in an empty directory extract the single-file archive there and run `pdflatex -halt-on-error two-turns.tex` three times. The bibliography and TikZ drawing are in the source.

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem, directed the investigation and specified the geometric, endpoint and verification requirements. OpenAI Codex developed the proof, examples, software, formal checks and manuscript. Internal fresh-context Codex reviews checked the graph argument and its use in the disks and polytope construction separately. They led to a more precise convention for the sign of a boundary incidence, a stronger adjacent-side obstruction and a clarification of when a host can accept an attachment. No external peer review is claimed.
