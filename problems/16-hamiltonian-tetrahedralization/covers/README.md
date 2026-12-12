# Cycle covers on the original vertices

[Preprint](../cycle-covers.pdf) · [LaTeX](../cycle-covers.tex) · [Single-file arXiv source package](../cycle-covers-arxiv.tar.gz)

A convex three-polytope admits a vertex-only tetrahedralization with a spanning 2-factor in its face-adjacency graph exactly when two of its vertices share no facet. For at least six vertices, the proof uses at most $4n-17$ cells. If all vertex pairs are cofacial, the dual of every mesh is a tree and the [tree construction](../descent/tree.md) gives a mesh with a Hamiltonian path.

At minimum degree four the paper also permits every even set of contacts among the true triangular facets at a suitable pole. At each cell exactly two triangular faces are selected, counting contacts. The pole must have at most one exceptional vertex as defined in the paper. The construction preserves the given coordinates, including coplanarities and nonsimplicial facets.

**The connectivity requirement in [TOPP 29](https://topp.openproblem.net/p29) remains open.** The selected subgraph can contain several cycles, including closed components invisible in a list of contacts. One cycle or two cycles suffice for a spanning path. The proof gives no such bound in general.

## Construction and independent replay

Use Python 3.10 or later with assertions enabled. No third-party packages are needed. Run from the problem folder.

```sh
python3 covers/replay.py
python3 covers/construct.py covers/square.json --out replay.json
python3 covers/verify.py covers/square.json replay.json
python3 covers/construct.py covers/joint.json --seed 2 --out paired.json
python3 covers/verify.py covers/joint.json paired.json
```

[construct.py](construct.py) accepts a JSON object with a list of distinct extreme points in `vertices`, as triples of integers or quoted rationals. Optional `apex` and `marks` use zero-based labels and apply to the minimum-degree-four construction. A mark is an unordered triple giving a true triangular facet through the pole. The program checks the chosen pole and searches for one if omitted. The optional seed varies the order of mergers and repairs. The local coloring tests use exhaustive search with propagation and can be expensive.

The output lists the cells and selected faces, including prescribed exterior contacts. For the all-cofacial case the program returns the internal transitions of an open path. [verify.py](verify.py) independently reconstructs the supporting facets and checks distinct labels, nonzero determinants, the exterior triangulation, opposite owners of every internal face, total normalized volume and every cell pair. For a pair the verifier finds separating functionals on facet normals and cross products of edge vectors. When vertices are shared it requires strict separation of each noncommon label from the common face for at least one of the supporting functionals. Summing consistently oriented functionals then gives strict separation away from that face. It reconstructs the selected paths and cycles. The `order` field lists all cells only for a single component.

## Tests

[replay.py](replay.py) reproduces the [ten-cell cycle](cycle.json) and the failure of every common apex on the [square-based example](square.json). At each possible apex a cycle cover would induce a coloring with monochromatic rim and every opposite face mixed. The test exhausts 80 rim-fixed colorings across the nine choices. The same points with apex 0 and seed 0 give two selected cycles of lengths four and eight. The example distinguishes failure of a construction from a negative answer to the original question.

| Input | Test | Result |
| --- | --- | --- |
| [Seven points](one.json) | One flat end, seed 6 | Six-cell path with both requested contacts |
| [Nine points](joint.json) | Two flat ends, seed 2 | Nine-cell path with both requested contacts |
| Regular octahedron | Switch on a planar quadrilateral | Four-cell path |
| [Fourteen points](quadrilaterals.json) | Prescribed local switch with two quadrilateral sectors, tested separately from the choice of reductions | Eight-cell passage in a twenty-cell path |

The replay also checks 272 even markings over all eligible poles of the seven-point and both nine-point inputs, tree cases, and a deliberately damaged certificate.

## Verification scope

Run Lean 4.19.0 from the Lean directory.

```sh
cd lean
lean -s 40000 SectorCharges.lean
lean -s 40000 CoversNine.lean
```

[SectorCharges.lean](../lean/SectorCharges.lean) verifies the local four-sector payment bounds and the two remaining corners of a receiving triangle. It also proves the numerical reserve, polygon and disjoint-interval inequalities. [CoversNine.lean](../lean/CoversNine.lean) reconstructs supporting facets from all 84 triples, checks the binary obstruction, and verifies all signed face incidences, the determinant sum and the cyclic order of the ten given cells. Both files report their axiom dependencies. The geometric implications, general coloring and parity argument, packing of simultaneous local changes and global discharging are written proofs.

Nazeeh Abdul-Hadi chose the unrestricted vertex-only question, specified exact checks on the original geometry and directed the investigation of boundary contacts and gluing. OpenAI Codex developed the proof, manuscript, programs and formal checks. Fresh-context Codex reviews separately examined the geometry, counts and exact certificates. These are internal checks.

## Rebuilding the paper

The archive contains one standard `amsart` source with inline bibliography and a TikZ figure. In an empty directory extract the archive, then run `pdflatex -halt-on-error cycle-covers.tex` three times. The checked build uses TeX Live 2026 with restricted shell escape. No external figures or generated data files are needed.
