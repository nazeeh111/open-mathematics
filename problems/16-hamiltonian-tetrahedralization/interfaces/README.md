# Preserving radial interfaces

[Paper](../radial-interfaces.pdf) · [LaTeX](../radial-interfaces.tex) · [Single-file submission archive](../radial-interfaces-arxiv.tar.gz) · [Lean scope](../lean/README.md#radial-interfaces)

The input fixes a convex three-polytope, a cone mesh from a tip and a list of triangular interfaces. A loss is one listed triangle absent from a new mesh. Every candidate mesh must use only the original vertices and have a Hamiltonian path through whole triangular faces. In the marked version the endpoint tetrahedra must contain their assigned boundary facets. A flat pair is a pyramid over a quadrilateral facet. In a strict pair, the projected diagonals cross and the two bases are distinct triangular facets.

The preprint gives a gluing criterion for projected convex polygons and an exact marked criterion when each polygon comprises at most two triangles. Theorems 1.2 and 1.3 concern the cost of retaining interfaces, including with free ends. Every instance produced by the reduction already admits a Hamiltonian mesh when the list is disregarded. The paper leaves [TOPP 29](https://topp.openproblem.net/p29) open.

## Exact replay

Use this directory in a checkout of the repository, Python 3.10 or newer, the standard library and assertions enabled. The following commands read the distributed files without altering them.

```sh
python3 -B certificate.py
python3 -B census.py
python3 -B make.py
python3 -B audit.py
python3 -B reduction.py
```

[certificate.py](certificate.py) reconstructs the triangle list from [the second catalogue row](../ladders/catalogue.txt), takes the five designated pairs, generates the cut clauses and constructs a refutation of the forbidden turn. It compares the complete serialization to [disk.json](disk.json). The embedded graph is a relabeling and dualization of one-based record 157 from `nonham42m4.pc`, 42 vertices, no faces of length three, in [Brendan D. McKay's collection](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html). The [collection terms](https://users.cecs.anu.edu.au/~bdm/data/) give [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [catalogue provenance](../ladders/README.md) for the filtering. No catalogue completeness assumption enters the proof.

[census.py](census.py) checks the sphere, labels, relative deletion order, two-site deletions, clauses and all 985 proof nodes. It counts colorings by extending two forests and checks the result independently by omitting at most one member per pair and searching for complementary matchings. Simple cycles are counted up to direction and choice of initial triangle.

| Singleton color on the rim | Forests | Both colors connected | Cycles meeting every tile |
| --- | ---: | ---: | ---: |
| 8 | 385 | 0 | 0 |
| 13 | 226 | 112 | 112 |
| 11 | 226 | 112 | 112 |

For the turn at 8, permitting an extra change at side 0–1 gives 36 cycles. Reversing 7–9 to 3–10 in a flat tile instead gives 90, of which 70 span every triangle. The latter labeling uses triangles 11 and 17 with vertex sets {9,10,3} and {7,3,10}, respectively. With just the flat pair at 9–12 and no relative order, the three forest counts are 0, 36 and 36.

[make.py](make.py) computes rational coordinates, recovers orders from the four color masks and expands the prism paths. It compares the complete result with [realizations.json](realizations.json). The only write modes are explicit `--write` arguments to `certificate.py` and `make.py`.

A row `[X,Y,Z,W]` denotes the point `(X/W,Y/W,Z/W)`, with all four entries integral and W positive. Multiplying all points by the same least common multiple of the fourth entries gives integral Cartesian coordinates. Index −1 is the tip at the origin. Each path is an ordered list of four-element vertex sets. A mark lists a pair of sites whose cone to the tip is the required face. Empty marks mean free ends.

[audit.py](audit.py) reads the two JSON files with [solid.py](../crossings/solid.py) and [check.py](../attachments/check.py). It reconstructs the incidence data, prescribed sides and endpoint requirements from the example parameters. It checks the initial and final solids on the same coordinates by exact support, incidence, extremality, pairwise intersection and volume tests. It also checks the projections, relative order, distinct cells, triangular path contacts, missing walls and the sets of local changes. No geometric or graph-generation routine from `make.py` is imported. Seven in-memory corruptions test the rejection of duplicated or missing turns, a mislabeled prism, a perturbed quadrilateral, a repeated cell, a broken path and a false loss.

| Realization | Vertices | True quadrilateral facets | Cells and losses, in order |
| --- | ---: | ---: | --- |
| Strict disk | 24 | 0 | 42/1, 42/0, 42/0 |
| Flat disk | 24 | 1 | 41/0, 42/0, 42/0 |
| Prism with k = 2 and s = 0 | 133 | 0 | 265/2, 265/0 |
| Prism with k = 3 and s = 1 | 197 | 1 | 395/2, 395/0 |

The disk orders have singleton sites 8, 13 and 11, respectively. Each prism lists the marked order followed by the free order. These meshes certify upper bounds. The exclusions of every smaller loss follow from the three-port argument and disjointness proof in the paper.

[reduction.py](reduction.py) enumerates the possible boundary connections of the matched-edge replacement and then constructs the reduction on the octahedral graph. Of 64 choices of consecutive pairings, 16 form a single A-trail. All 16 and an ordinary spanning-tree order are checked after expansion on 2,837 sites and 5,670 triangles including the opening. There are 762 pairs. The tree order also uses 19 additional permissions. This is a combinatorial test. The simultaneous geometric realization and the general reduction are proved in the paper.

## Lean and paper

From this directory with Lean 4.19.0 and its standard library, run the following. The two input certificates are [disk.json](disk.json) and [forced.json](../pairs/forced.json), the latter imported with the existing Boolean proof checker. Use a separate empty directory for the compiled modules.

```sh
cd ../lean
export LEAN_PATH="$(mktemp -d)"
lean -j 1 -s 40000 -DwarningAsError=true -o "$LEAN_PATH/Paired36.olean" Paired36.lean
lean -j 1 -s 40000 -DwarningAsError=true -o "$LEAN_PATH/InterfaceDisk.olean" InterfaceDisk.lean
lean -j 1 -s 40000 -DwarningAsError=true InterfaceDiskCheck.lean
```

The kernel checks nonexistence of a coloring with the forbidden turn, both colors on every tile and both color classes connected in the indicated triangulation. It also checks four positive cycle orders. The separate import checks the statements and rejects the two witnesses with the original restrictions restored. The general cycle criterion, geometry, realization, complexity and optimality proofs are outside this formalization.

Extract the submission archive into an empty directory. Run `pdflatex -halt-on-error radial-interfaces.tex` three times there. The only source file contains all mathematics, diagrams and references.

Nazeeh Abdul-Hadi designed the research framework, selected the problem, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the mathematical arguments, implementation, formal checks and manuscript. Review within the project is internal. No external peer review is claimed.
