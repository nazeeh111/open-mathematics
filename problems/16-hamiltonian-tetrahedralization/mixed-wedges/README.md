# Mixed wedges and Hamiltonian tetrahedralizations

[Paper](../mixed-wedges.pdf) · [LaTeX](../mixed-wedges.tex) · [arXiv source](../mixed-wedges-arxiv.tar.gz)

For a vertex $p$ take the graph $H_p$ induced by the vertices not sharing a facet with $p$, using true polytope edges. If it is a connected nonempty cactus and each cycle has two consecutive private vertices, requiring three on a quadrilateral, the paper gives a vertex-only Hamiltonian dual cycle on at most $2n-6$ cells. A cycle vertex is private when its component after deleting the edges of that cycle is a tree. The trees can have arbitrary size and branching.

The path results allow total cycle rank at most two, including disconnected graphs, and connected graphs of rank at most three. The local wedge theorem gives a passage with two specified contacts. The unrestricted [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Reproduce the tests

Run in this directory with Python 3.10 or later, assertions enabled, and Lean 4.19.0. The mesh tests share the [independent auditor](../cactus-meshes/audit.py) and section operations from [cactus-meshes](../cactus-meshes/). For an isolated staging copy, pass that directory as the first argument of `wedge.py`, `petals.py` and `pentagon.py`.

```sh
python3 -B wedge.py
python3 -B petals.py
python3 -B pentagon.py
python3 -B corners.py
lean --trust=0 -j1 -s 40000 -DwarningAsError=true BandBudget.lean
lean --trust=0 -j1 -s 40000 -DwarningAsError=true CornerRoutes.lean
lean --trust=0 -j1 -s 40000 -DwarningAsError=true TieOrders.lean
```

* [wedge.py](wedge.py) checks 183 exact wedges including 90 straight wedges. Its 976 mesh checks include intermediate pieces and 54,883 pairwise separation checks. A dash denotes a bare sector. I, A and O place the red neighbor inside, on or beyond the projected chord. T uses a chain of three red sites. P, X, S and R give variations with cofacial ends.
* [petals.py](petals.py) verifies the six rational examples with two or four triangular blocks and a degree-four red leaf attached at every private corner. The total is 8,918 pair checks. [pentagon.py](pentagon.py) verifies both alignments and the twenty-cell cycle on the fifteen-site example, with 361 pair checks.
* [corners.py](corners.py) and [hunt.py](hunt.py) enumerate the fillings of a five-sector subregion with fixed boundary triangles. The ten-site tests give seven fillings and two admissible orders in the simplicial case, four fillings and no admissible order in the second case. A diagonal change on a supporting quadrilateral gives the stated eleven-cell cycle. The negative calculation is local to the prescribed contacts.

## Formal scope

[BandBudget.lean](BandBudget.lean) checks the count recurrences and final inequality. [CornerRoutes.lean](CornerRoutes.lean) verifies six triangular corner orders, entry and exit, disjoint substitution and cycle closure. [TieOrders.lean](TieOrders.lean) excludes every admissible order on the four listed fillings and verifies the positive eleven-cell cycle after the diagonal change. The twelve axiom reports contain only `propext`, `Classical.choice` and `Quot.sound` or no axioms.

The geometric constructions, graph structure, completeness of the finite list from the coordinates, and global theorems are written proofs. See [Windows and pinches](../window-meshes.pdf) and [Pendant cycles](../pendant-cycles.pdf) for earlier constructions used here.
