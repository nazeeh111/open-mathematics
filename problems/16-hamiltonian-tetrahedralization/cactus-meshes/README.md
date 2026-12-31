# Hamiltonian tetrahedralizations from cactus duals

[Paper](../cactus-meshes.pdf) · [LaTeX](../cactus-meshes.tex) · [arXiv source](../cactus-meshes-arxiv.tar.gz)

A triangle in the input mesh may contain at most one interior edge. This is equivalent to requiring a cactus dual, in which two different simple cycles share at most one cell. Two opposite interior edges may belong to the same tetrahedron.

On $n$ vertices the algorithm produces a traversal using at most $2n-7$ tetrahedra. If the input dual contains a cycle the default output is a cycle. There is no bound on the tree of rings or on the sizes of polygonal facets. All points retain their coordinates.

The paper also gives a passage between the two strict boundary faces of a terminal sector in a bridgeless chamber. This lets a branching piece take the place of one visit in a larger traversal. Across a full triangular section, any cactus piece can be inserted this way. The host can have an arbitrary mesh with a traversal.

## Replay

Use Python 3.10 or newer, with assertions enabled, and Lean 4.19.0. Run in this directory.

```sh
python3 -B controls.py
python3 -B examples.py
lean --trust=0 -j1 -s 40000 -DwarningAsError=true CactusMesh.lean
```

The Python checks use only the standard library. [controls.py](controls.py) verifies the six-site passage in the paper, checks four successive clips inside one heptagonal facet, rejects three damaged outputs and detects an inadmissible triangle in a valid mesh of a pentagonal bipyramid. [examples.py](examples.py) constructs the examples with rational coordinates. It tests all 144 eligible directed openings in the first five rows of Table 1. The two 48-vertex hulls have 22 rings, with 67 initial cells and 76 cells in the resulting Hamiltonian cycle. One hull has a quadrilateral facet.

[Audit code](audit.py) checks supporting facets and extremality, exact sixfold volume, positive cell volume, face incidences, separation of every pair, and the requested order. The 109,122 pair checks in the paper count the run of `examples.py` alone.

## Using the constructor

[Cactus construction](cactus.py) uses integer labels. A homogeneous row $(x,y,z,d)$ with $d>0$ represents the point $(x/d,y/d,z/d)$. Input cells are sorted tuples of four distinct labels.

```python
from audit import Audit
from cactus import solve
from examples import tree

P, T = tree(layers=2, order=4, flat=True)
check = Audit(P)
check.mesh(T)
route, closed, events = solve(P, T)
check.mesh(route, path=True, cycle=closed)
assert closed and len(route) == 34
print(route)
```

The constructor assumes a valid input mesh on its convex hull. `extract` checks the cactus condition and gives the chamber tree and the ring data. `Chamber.whole` and `Chamber.chain` implement the two passage states, and `attach` joins a single chamber at a section. The optional `start` argument of `solve` is for testing other assembly orders. Leave it unset to start in a cyclic chamber whenever one exists. The Python implementation is a reference implementation for exact examples and uses recursion on the tree.

## Scope of the proof

[CactusMesh.lean](CactusMesh.lean) proves the numerical bounds for arbitrary finite derivations of the operation counts. With $d$ vertices beyond the four shared vertices, a whole passage or chain uses at most $2d$ cells, and a filled region at most $2d+1$. The row calculation also accounts for savings at substituted sectors. The five axiom reports use only `propext` and `Quot.sound`. Earlier [boundary path](../lean/CactusPorts.lean) and [section attachment](../lean/CapAbsorption.lean) calculations concern related discrete operations.

The geometry, decomposition into chambers, actual incidence of contacts and correctness of the global construction are proved in the paper. The general case of [TOPP 29](https://topp.openproblem.net/p29) remains open.
