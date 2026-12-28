# Hamiltonian cycles across one triangular annulus

Read the [paper](../one-layer.pdf) or its [standalone LaTeX source](../one-layer.tex).

Triangulate two polygons, one by a fan. Walk around the strip between them, recording which polygon supplies each triangle's base. A gap counts the fan letters between two successive letters from the other polygon. For the positive results every gap must have at least one letter.

Set aside the one or two gaps containing the rim sides through the fan center. Count the even gaps among the rest. The table gives the largest count for which each request is guaranteed. Requests are separate.

| Request on a Hamilton cycle in the triangle dual | Two gaps set aside | One gap set aside |
| --- | ---: | ---: |
| No extra request | 5 | 6 |
| Visit all triangles at a specified fan ear tip consecutively | 2 | 4 |
| Take a specified pair of edges at one node | 0 | 0 |

Without an extra request, a cycle also exists through 47 and 56 sites, respectively, regardless of the count. These size bounds are sharp.

## Reproduce the checks

From this directory use Python 3.10 or later with its standard library and assertions enabled.

```sh
python3 -B check_layer.py
python3 -B crosscheck.py
```

The first command ends with `All checks passed.` The second reports the small graphs and exact geometry, then 64 alternating examples and 117 other examples. An assertion failure or a nonzero exit means verification failed. Neither command needs a network connection or a data download.

* `states.py` implements the five-contact calculations. A string such as `LXRV` pairs L with X and R with V. Each set collects alternative matchings for a whole block. The induction retains inclusion-minimal sets. Its ordinary family sizes are 10, 63, 138, 198, 228, 267 and 246. The fan ear sizes are 25, 75, 138, 168 and 165. The turn check uses 179 marked sets and 250 marked closures. At word lengths 44, 51 and 52 the size check retains 481, 474 and 491 sets.
* `check_layer.py` runs the induction, reconstructs the sharp examples and verifies the 74-triangle order and 69-cell pull in the separate example with empty gaps. It builds the four-connected spheres at 89, 90, 170, 425 and 500 sites. It checks the vertex links, three-cycles and the five edges leaving each copy of the block with no admissible state.
* `crosscheck.py` works directly with triangles. Its cycle counter follows pairs of cut edges as one node at a time is added to the graph. The first command uses this counter to test the obstructions without relying on the block calculations. On the two examples where a specified fan ear cannot be visited consecutively, the total cycle counts are 340 and 14,688. The second command also enumerates perfect matchings on small cubic graphs and checks their complements. It tests the square-facet example by scaling every coordinate by five, using integer determinants, and checking supports, volumes and all three pairs of stacked contacts.

The arguments in the paper extend the finite calculations to all sizes and justify the geometric subdivisions. The lower bound for every pull concerns a specific construction on the given vertices. In the examples with no four vertices coplanar, the cited inner polygon theorem supplies a different mesh with a Hamilton cycle. The general tetrahedralization question remains open here.

## Build the paper

From the parent directory run the following command three times. All diagrams and references are in the source.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape one-layer.tex
```
