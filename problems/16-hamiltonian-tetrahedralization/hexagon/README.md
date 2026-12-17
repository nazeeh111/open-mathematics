# Pairings on a hexagon and a seven-sided boundary

[Preprint](../hexagonal-cycles.pdf) · [LaTeX](../hexagonal-cycles.tex) · [Single-file submission archive](../hexagonal-cycles-arxiv.tar.gz)

For a triangulated hexagonal disk with every degree even, the weak dual has no spanning path. The paper produces two disjoint paths giving a spanning cycle after the six triangles of a fan are added. A second choice of the two paths handles a seven-sided boundary where the parity count alone allows a spanning path. The proofs allow arbitrarily large distance from the boundary.

The geometric conclusion covers simplicial convex 3-polytopes if a vertex has degree at most seven and every nonneighbor of that vertex has even degree. The paper gives separate compatibility and true-edge tests for polygonal facets. A path at the original vertex, a path obtained by pulling at another vertex, and a path after section substitution are different conclusions. The negative examples concern particular restrictions. None is a counterexample to [TOPP 29](https://topp.openproblem.net/p29).

## Reproduction

Run from this directory with Python 3.10 or later, the standard library and assertions enabled. The default commands compare against committed witnesses without modifying them.

```sh
python3 -B prescribe.py
python3 -B incidence.py
python3 -B check.py
python3 -B seven.py
```

- [prescribe.py](prescribe.py) constructs the twelve-site sphere in the sharpness example. It checks the facial three-cycles and the nine perfect matchings of the incidence graph. Ten ordered factors occur, eight cycle-breaking. Among 312 feasible three-incidence prescriptions, all 144 using both directions extend, and 27 of the remaining triples fail. The code also checks the coefficient identity within the theorem's range.
- [incidence.py](incidence.py) builds both completions and enumerates factors by choosing pairs of incidences at black triangles. Through 28 disk triangles it compares the full list with direct enumeration of disjoint pairs of perfect matchings. It checks changes of direction on every alternating-cycle swap, leading coefficients for the opposite prescriptions at two tips, the rooted tree rule and the two path pairings. The columns after `coverage` give ordered factors, cyclic complements, cyclic complements with mixed directions at the tips, tested prescriptions and cycle-breaking orders with mixed directions. A 26-triangle diagnostic exercises cancellation even after the opposite directions have been specified.
- [family.py](family.py) implements the ring coordinates and supports, selects a compatible leaf interval and constructs the tetrahedra. Each file `h1s.json` through `h4s.json` records a simplicial hull. The suffix `q` gives one quadrilateral. The examples have 13, 19, 25 and 31 vertices. All coordinates have been multiplied by a common positive integer to clear denominators.
- [check.py](check.py) runs independently of the generators. It reconstructs supporting planes from all triples, checks the contacts against the tree and the recorded boundary cycle, and derives the ordered tetrahedra from the interval deleted from that cycle. It checks volumes and the two sides of every internal triangle by integer determinants. It also checks the successful change of diagonal on the same quadrilateral. Its negative tests use another valid cycle that splits the chosen apex interval and four changes of contact to an interior index.
- [seven.py](seven.py) derives the second type of cover by a same-direction prescription. It replaces one triangle by six. It generates the files `seven1.json` through `seven4.json`, with 16, 22, 28 and 34 vertices, by solving the two harmonic coordinate equations and integrating the changes of the planes. Coordinates are strings representing rational numbers. The checking routine uses those coordinates to test strict facet supports, the full face count, the forced six-cycle obstruction, all three paths and the resulting tetrahedralization. The original matching is verified by regeneration and byte comparison in the default command. The function `check(record)` tests the expanded disk and mesh. The replacement uses the explicit substitution in the paper.

The two generators `incidence.py` and `seven.py` accept `--emit` to replace their respective JSON files. Triangle indices start at zero with the disk, followed by the ring in side order. Each path records a pair of side labels and an ordered list of triangle indices. Cells are ordered along the Hamiltonian path. The ordering of the four vertices within each cell is immaterial.

## Verification scope

Run the following from this directory with Lean 4.19.0.

```sh
cd ../lean
lean -j 1 -s 40000 HexDirection.lean
lean -j 1 -s 40000 HexPairs.lean
lean -j 1 -s 40000 SevenRim.lean
```

[HexDirection](../lean/HexDirection.lean) treats the integer sign, the spread of forced directions, leading terms and the positive sum after grouping. [HexPairs](../lean/HexPairs.lean) treats noncrossing pairing and alternating-word arguments. [SevenRim](../lean/SevenRim.lean) proves that a spanning order with black excess one is impossible for a properly two-colored graph with the three specified white neighborhoods. The files use the standard Lean libraries. They do not formalize the whole preprint. The correspondence between those data and the embedded graphs, the input graph theorems, the reductions and the exact geometric arguments are written proofs. The finite computations check examples and have no role as assumptions in the existence proofs.

To rebuild the paper, extract the archive into an empty directory and run `pdflatex -halt-on-error hexagonal-cycles.tex` three times there. Its figures are drawn with TikZ and its bibliography is included.

## Contributions and review

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem, directed the investigation and set its geometric, endpoint and verification requirements. OpenAI Codex developed the arguments, examples, programs, formal checks and manuscript in this investigation. Fresh-context Codex reviews tested the claims and identified checks to strengthen, including the relation between a cycle and its deleted interval. The change of diagonal on the quadrilateral emerged during review. These were internal reviews. No external peer review or resolution of the general problem is claimed.
