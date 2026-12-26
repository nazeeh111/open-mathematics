# Hamiltonian cycles beyond pulling in five-connected polytopes

[Paper](../five-connected.pdf) · [LaTeX](../five-connected.tex) · [Self-contained arXiv source](../five-connected-arxiv.tar.gz)

For each even $k\ge4$ the construction gives a simplicial sphere on $123k/2+2$ vertices, with vertex connectivity five and maximum degree at most sixteen. The following statements hold for **every convex realization**, including realizations with coplanar nonfacial quadruples.

* Every pulling dual needs at least $k/6-2$ **vertex-disjoint paths** to cover it.
* Two overlapping cycles cover one specified pulling dual. A set of $3k-1$ disjoint strict flips gives a Hamiltonian dual cycle from that pull.
* Relative to any fixed vertex, every Hamiltonian tetrahedralization omits at least $(k-18)/15$ cells of its cone. It has at least $(k-18)/30$ tetrahedra and at least $(k-18)/480$ interior edges missing the vertex.

A separate gluing theorem permits arbitrary polygonal facets in the surrounding hull. A particular disk of 41 triangular facets supports every nonempty noncrossing prescription of one or two passages, after at most one strict flip in its cone region. Five of the twenty prescriptions work already on the unchanged disk. The paper also proves an existence theorem when contracting such patches to pentagons leaves a triangle-free map. The construction does not settle [TOPP 29](https://topp.openproblem.net/p29) for arbitrary convex polytopes.

## The disk

[patch.json](patch.json) gives the labeled triangles, omitted labels and 51 path certificates. A word such as `02/34` pairs sides 0 and 2 and sides 3 and 4. Each path lists triangle indices. The five unmodified rows and the final apex row use all required triangles. The other 45 rows are three choices for each of fifteen matchings. The choices of a single omission meet every adjacent pair around private vertex 3. Any one strict forward flip there admits the required insertion.

The input is adapted from Brendan D. McKay's [plane graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) on the [data site](https://users.cecs.anu.edu.au/~bdm/data/). Use record 792, starting at 1, in the [bundled original file](https://users.cecs.anu.edu.au/~bdm/data/nonham44m4.pc), SHA-256 `d2261fc62b7bc084db847ba79cbccfc8154a1be15dad3cc3ba466ffebb48c004`. The adaptation takes the spherical dual, starts labels at 0, removes triangles 15, 24 and 33 and redraws the disk. The paths, geometric repair and assembly are new work in this investigation. No classification of all cubic maps is needed.

## Replay

Run these commands from the problem directory with Python 3.10 or newer and assertions enabled.

```sh
python3 pentagons/patch.py
python3 pentagons/audit.py
python3 pentagons/family.py 26 /tmp/pentagon-rebuilt.json
cmp pentagons/k26.json /tmp/pentagon-rebuilt.json
python3 pentagons/audit.py /tmp/pentagon-rebuilt.json
```

[patch.py](patch.py) rebuilds the labeled sphere from the exact binary record. It checks disk links, rim data, every short cycle, the path certificates and all 75 combinations of an available spoke with a matching requiring a change. It recovers the edges and triangle labels from the LaTeX diagram and compares the printed tables to the data. Enumerating mixed binary vertex assignments and rejecting closed components gives respectively 56, 54, 84, 54 and 56 routings of types `01/23`, `01/24`, `01/34`, `02/34` and `12/34`. The proof of the exclusions by degree counting is in the paper.

[family.py](family.py) builds the split radial map of the prism, substitutes the disks, solves rational equilibrium equations and reuses the [earlier lift](../hard-instance/generate.py). An integer grid is accepted only when all facet supports are strict. The file includes the vertex coordinates as integers, the index of the pulling apex, the original pairs of tetrahedra to change, the cyclic order of all the final tetrahedra, maps from disk labels to the full vertex set and the two overlapping cycles. In each array the labels start at zero.

[audit.py](audit.py) reads this output independently of the constructor. It reconstructs the hull triangles from face incidences, checks all supporting inequalities, volume, all short cycles, the disk decomposition and the counts at black vertices. The signed five-point circuit of each replacement must have its segment on the two old tips. The resulting cell set must equal the order in the file with no duplicate, missing or additional cell. Every consecutive pair, including the closing pair, shares a triangle.

| Quantity for the [integer example](k26.json) | Value |
| --- | ---: |
| Vertices | 1,601 |
| True triangular facets | 3,198 |
| Lower bound on paths in every pulling partition | 3 |
| Pull at vertex 220 | 3,193 cells |
| Length of each of two overlapping cycles | 3,116 cells |
| Disjoint strict flips | 77 |
| Length of the final Hamiltonian cycle | 3,270 cells |

## Formal verification

Run `lean -s 40000 PentagonPatch.lean` from [lean](../lean/) with Lean 4.19.0. [PentagonPatch.lean](../lean/PentagonPatch.lean) reads the JSON labels as closed Lean expressions. The kernel checks the disk degrees, the five cyclic positions, coverage, adjacency, terminal incidence, all choices of omitted triangles and the private-apex order. It proves the numerical implications of the color-component, path-partition and cell-change inequalities. The axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No unfinished proofs or new axioms are used. The geometric derivations, map and connectivity proofs, extension of the coloring, construction of the tour and applicability of the inequalities are written mathematics. The 1,601-vertex input is checked by integer arithmetic in Python.

## Contributions

Nazeeh Abdul-Hadi selected the problem and required the vertex-only and face-adjacency conditions, a seam-aware gluing theorem, exact geometric checks and an all-mesh exclusion for a negative answer. OpenAI Codex developed the disk calculation, gluing and family proofs, the verification software and the manuscript. Internal independent review distinguished path partitions from covers permitting overlaps and supplied the two-cycle observation. The prior graph and source data are credited above and in the paper. This repository contains preprints and does not assert journal acceptance or arXiv submission.
