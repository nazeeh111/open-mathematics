# Lifting heights and vertex transversals

The [preprint](../affine-lifts.pdf) gives two obstructions to constructing Hamiltonian tetrahedralizations. The [source](../affine-lifts.tex) and the [standalone submission archive](../affine-lifts-arxiv.tar.gz) include the proof and finite input.

For one family, if a nontrivial regular subdivision has any Hamiltonian vertex refinement, its heights require linearly many affine functions in a pointwise minimum representation. A linear lower bound also holds for the number of nonzero heights after subtracting an affine function, with at least one negative residual. These statements follow from the simultaneous rank argument. They include arbitrary real weights, ties and nonregular refinements.

For a second family, every set of vertices meeting every tetrahedron in a Hamiltonian mesh has size at least a constant times the square root of the number of vertices. This includes all meshes on the fixed geometry. A cut through disjoint triangular disks counts changes of the opposite vertex. The examples also admit regular Hamiltonian dual cycles. They do not answer TOPP 29 in general.

## Integer example

Run from this directory with Python 3.10 or later. The programs use the standard library.

```sh
python3 construct.py
python3 audit.py
```

The [constructor](construct.py) regenerates [narrow.json](narrow.json) in memory and checks its complete byte sequence. The optional `--emit` writes the data. It imports the project’s [unit-stress roof construction](../simple/owner-panels.py), [cycle splices](../factors/terminal-cycle.py), [the imported search module](../degree4/deletion84.py) and the [gluing code](../gluing/assemble.py). The file contains integer coordinates, the shell triangles, an ordered cycle, one local coordinate chart, six lists of seven disk embeddings and a copy of the 21-vertex cap with two pulling orders. A disk embedding maps each local label to the indicated global index. The cyclic orders on the 21-vertex cap use zero-based face indices from the preprint. The chart indices within each panel correspond to its global labels in increasing order.

The [independent audit](audit.py) imports none of the project code. It reads the saved integers and reconstructs adjacency and supporting planes. The finite checks include

- 38 strict cap facets, no four-clique, two different contact pairs, and no spanning cycle in the capped triangle dual after 233,274 recursive calls
- 818 extreme vertices and 1,632 strictly supporting triangular facets
- 1,584 positive-volume tetrahedra, the exact boundary, 3,217 edge links, equality of volumes and opposite signs at all 2,352 internal triangles
- distinct tetrahedra with whole triangular contacts in the supplied order, including closure
- consistent projection of each panel and 1,608,156 strict determinant comparisons for the common order of all 683 external labels at each of 393 directed edges per panel.

The last number is $6\cdot393\cdot682$. The true hull edge puts the projected rays in a common open halfplane, so consecutive comparisons certify the order. In particular, the test does not sample owner sets. Theorem 1.1(3) and Corollary 4.2 give at least $(6-5)(8-5)=3$ endpoint slots if five vertices meet every tetrahedron or every interior edge. A Hamiltonian path has just two slots. The integer certificate is for this transversal result. It does not claim the generic hypotheses of the lifting-height proof or general position of the 818 points.

SHA-256 of `narrow.json` is `c95d9935b60e968f9816b120bb3ebf3f7d20a7aa3b694f2244a516a9c8175b89`.

## Scope and sources

The [Lean audit](../lean/README.md#lifting-heights-and-vertex-transversals) covers the row variation lemma, scalar inequalities and combinatorial steps. The continuous geometry, generic choices, path-cover proof and the binding to the integer certificate are outside these new Lean proofs. The earlier [formal non-Hamiltonicity check](../lean/Fragment38.lean) concerns the graph used here.

The cap is the dual of the first 38-vertex graph without triangular faces in [Brendan McKay’s catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [original record file](../hard-instance/nonham38m4.pc) is converted to dual triples and relabeled. The use of a punctured non-Hamiltonian graph follows [Escalona, Fabila-Monroy and Urrutia, Section 4.1](https://arxiv.org/abs/1210.5484). Earlier [angular estimates](../simple/owner-growth.md) and [sparse-height bounds](../simple/sparse-weights.md) are superseded quantitatively in the stated regimes.

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem and directed the investigation with exact geometry, endpoint and verification requirements. OpenAI Codex developed the proofs, examples, code, formal checks and manuscript. Fresh-context Codex reviews examined the proof and finite example. These were internal checks. No external peer review is claimed.
