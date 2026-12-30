# Joining exterior paths through a bipyramid in a tetrahedralization

[Preprint](../paired-fans.pdf) · [LaTeX](../paired-fans.tex) · [arXiv source archive](../paired-fans-arxiv.tar.gz)

Start with disjoint paths through all cells outside a convex simplicial bipyramid. Each path has two distinct end contacts on the bipyramid. A contact can be used only once across the collection. The two faces of a pair may be far apart. The paths do not have to be components of the exterior dual.

The construction keeps every exterior path as one interval, changing only the bipyramid. If an exterior interval is first or last, its end contact need not be used. All other prescribed contacts are used. The two pole cones on a common triangulation of the rim work unless every corner is paired horizontally, with the pole alternating around the rim. This one pattern requires a different filling. Taking all tetrahedra around the pole segment gives a cycle in that case.

For a convex fan on a boundary edge, with the two end triangles unmarked, adjoining the closing cell reduces the question to the same construction. In particular, if every cycle of a spanning 2-factor meets one edge star of either stated type, the construction joins them into a Hamiltonian path. It allows polygonal facets of the surrounding polytope. The proof assumes the central region is convex and its specified triangles are actual facets there. The existence of such an edge star meeting every cycle is open in general. [TOPP 29](https://topp.openproblem.net/p29) asks for an unrestricted traversal.

## Using the constructor

Use Python 3.10 or newer with assertions enabled. No external packages or data are required. From this directory run

```sh
python3 -B replay.py
python3 -B coordinates.py
python3 -B alternate.py
```

To reproduce the ladder drawn in the article, run this example from the same directory.

```python
from pairs import construct

matching = [(0, 14), (2, 4), (5, 7), (9, 11), (10, 12)]
order = construct(8, matching)
print(order)
```

In [pairs.py](pairs.py), side `i` joins rim sites `i` and `i+1`, read cyclically for the bipyramid. Its two triangular contacts have labels `2*i` and `2*i+1`, at poles `-1` and `-2`, respectively. An input pair specifies a separate exterior path between the two indicated contacts. In the output, an integer is the zero-based index of an input path. A frozen set of four integers is the tetrahedron on those vertices. An exterior path can be read in either direction, chosen according to the adjacent cell or cells. Each index and cell occurs once.

For a boundary fan use `construct(m, matching, boundary=True)`. Here there are `m` sides, `m+1` rim vertices indexed from zero, and no marks on the end faces. The geometric hypotheses of the article are assumed by this combinatorial construction.

## Verification

- [replay.py](replay.py) recognizes the returned tetrahedra as an axial fan or two copies of a polygon triangulation, with a closing cell in the boundary case. It checks the whole boundary, no crossing between diagonals, all contact incidences, each direct step and exact coverage. The default test enumerates every partial matching through five sides, then tests larger inputs through 121 sides. An optional integer argument sets the exhaustive limit. The count increases quickly.
- [coordinates.py](coordinates.py) checks both integer examples using supporting planes, opposite face orientations, exact edge clipping and determinants. In the first a cover by six cycles on 21 cells becomes a path on 25 cells. One pair meets only at a vertex. The second example realizes the exceptional alternating matching with 24 cells. The sixfold volumes are 340840000 and 339360000.
- [alternate.py](alternate.py) independently enumerates all common triangulations of rims with 4, 6, 8 and 10 vertices. Direct Hamiltonian path search rejects all 2, 14, 132 and 1,430 respective choices under alternating marks. The axial filling succeeds in each size.

These tests illustrate the written proof. The induction, the geometry of all realizations and the application to cycle covers do not rely on finite enumeration. The earlier [matching construction](https://github.com/nazeeh111/open-mathematics/blob/a3034ceb11ba777549a61738f2fe78e13ea7137a/problems/16-hamiltonian-tetrahedralization/factors/marked-prism.md) concerns pairs of adjacent facets.
