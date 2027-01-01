# Pentagonal insertions and Hamiltonian tetrahedralizations

[Article](../pentagonal-insertions.pdf) · [LaTeX](../pentagonal-insertions.tex) · [Standalone arXiv source](../pentagonal-insertions-arxiv.tar.gz)

The question in [TOPP 29](https://topp.openproblem.net/p29) asks for a tetrahedralization on the given vertices whose face-adjacency dual has a Hamiltonian path. This paper gives a sufficient condition in the original coordinates, including on polygonal facets.

## What can be glued

Start from a five-connected triangulated sphere and choose a center. Color its neighbors green, the sites at distance two red and the rest beyond them blue. In each block of the blue graph of order at least four, require three neighbors outside that block per site, counted in the original sphere. This is the hypothesis of the [polygonal block theorem](../polygon-blocks.pdf).

Theorem 1.1 allows insertions at independent degree-five sites with exactly two green neighbors. Each inserted disk must supply all twenty noncrossing requests on the five triangles at its boundary in the given coning geometry. The new disk must be an actual patch of the far disk from a vertex of the input.

* At a surviving triangle, any two lateral faces can be prescribed as ends. A green edge in the triangle also permits a dual cycle. Corollary 7.1 uses the two prescribed contacts to replace a visit at a triangular section.
* At a further independent eligible site one single pair is guaranteed. If it has no blue neighbor, all twenty requests are available. Such an output can be used as a new input.
* Theorem 3.1 supplies full pentagons from a block excursion advancing just one green edge. This allows empty arms, including sites with only one neighbor outside their block, under the red-neighbor hypothesis of that theorem.
* Theorem 8.1 gives spheres on $5k+1+5(s+t)$ sites for every even $k\ge14$ and positive $s,t$. They fail the original block condition for every center and cannot be assembled by repeated joins from five-connected spheres with a forest beyond distance two. All twenty requests at the specified vertex are served in every convex realization.

Arbitrary wider excursions with empty arms remain outside the argument. No impossibility is inferred from a missing table entry. The general problem remains open here.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled, C++17, Node.js with ES modules and BigInt, and Lean 4.19.0. Work from a copy of this directory with sibling directories [blue-forests](../blue-forests) and [blue-cacti](../blue-cacti). The companion inputs used here are pinned at [52d968c4](https://github.com/nazeeh111/open-mathematics/tree/52d968c4dd975603535b17c999f46ca6d901a885/problems/16-hamiltonian-tetrahedralization). The emitter also accepts explicit paths to those two directories as arguments, in that order. All other checks are standalone once the common input has been emitted.

```sh
python3 -B emit.py > tables.txt
python3 -B fixed.py
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror insertions.cpp -o insertions
./insertions < tables.txt
node marked.mjs < tables.txt
python3 -B example.py
lean -t0 -s 40000 -j1 -DwarningAsError=true PentagonalInsertions.lean
```

[emit.py](emit.py) reads the 286 bridge and 121 triangular tables in the [cactus input](../blue-cacti/mixedbases.txt). It rebuilds the pure arm and opening bounds using the ordinary omission and angle tests. For full replays of the geometric inputs see the earlier instructions for [forests](../blue-forests/README.md), [triangular cacti](../blue-cacti/README.md) and [polygonal blocks](../polygon-blocks/README.md).

[fixed.py](fixed.py) verifies small joins, the cycle tests with no variable strip, and the two-triangle corner extension. [insertions.cpp](insertions.cpp) recomputes the finite invariant, all enlarged sector products and all variable opening tests. It uses the endpoint method of the earlier polygonal block checker. [marked.mjs](marked.mjs) independently checks the marked word invariant with a graph traversal on port labels and just three state variables. Starting with the proposed 23 bridge masks it checks closure and the exact 31 marked arm minima. A final row of 91 marked bounds gives 67 bridge inputs and 29 complete root tests. This smaller calculation covers marked words only.

| Check | Result |
| --- | ---: |
| Marked bridge family through stabilization | 8, 12, 20, 22, 23, 23 |
| Final prefix entries and inclusion tests | 1,276 and 1,104,459 |
| All arms and arms other than short ones | 507 and 669 |
| Diagonal family through stabilization | 531, 1,767, 1,917, 1,921, 1,921 |
| Classes at a diagonal | 10, 793, 1,140, 1,277, 319 |
| Triangular-block openings, center and side | 55,306,341 and 57,061,989 |
| Large-block side tables and interior products | 703 and 3,376,386 |

[PentagonalInsertions.lean](PentagonalInsertions.lean) proves five statements. The request count, all twenty corner substitutions and the new 32-entry letter are kernel computations with no axioms. The two rank inequalities use propositional extensionality, classical choice and quotient soundness. Lean does not formalize the projection, block decomposition, large searches, or the theorem for convex polytopes.

## One exact traversal

[example.py](example.py) constructs and checks 81 integer vertices. The true hull has 236 edges and 157 facets including one quadrilateral. The checker verifies supporting signs, five-connectivity, failure of the old block condition even with a cofacial first step, all 153 cells, all 152 transitions and the two stated ends at `g3`. It compares the determinant sum on the boundary with the cone sum and checks signs on opposite sides of internal triangles.

```sh
python3 -B example.py --json > example.json
shasum -a 256 example.json
```

The JSON lists vertex names and coordinates in corresponding order, boundary triangles, the flat diagonal joining two of them into the quadrilateral, the apex and the ordered tetrahedra. Indices start at zero. Its newline-terminated SHA-256 is `9bc79f7db99559844c7bc3413b23c2e56a3010bacbe65113d625d4c87a07aae8`. It certifies one traversal. The other requests follow from the mathematical argument.
