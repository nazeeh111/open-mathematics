# Cycles through a spanning polygon

The [paper](../zipper-cycles.pdf) proves the general result. This directory tests the combinatorial algorithm and its output. The geometric deduction is a proof in the paper.

Use Python 3.10 or newer with assertions enabled and no external packages. In this directory run

```sh
python3 -B check.py
```

The first four columns give the number of sites, pairs with two complementary ears, pairs with three complementary ears and turns tested. Every opening contains the site labeled zero. Every pair is tested for three turns. The loop covers 6,900 ordered pairs and 20,700 choices of turn through ten sites. The final check runs all three turns on each of eight further examples, including the indicated choice for each pivot triple. The examples are supplied as triangle lists in `arms.json`. Its keys are the pivots in order from corners A, B and C. Each value lists the singleton corner, triangles of X and triangles of Y.

For another instance give `Pair(X, Y)` lists of unordered triples of integer site labels. Use labels 0 through n minus one in their cyclic order along the cut and put the opening first in X. The other triangles may be listed in any order. For example

```python
from zipper import Pair

X = [(0,2,4), (0,1,2), (2,3,4), (4,5,0)]
Y = [(0,1,5), (1,2,3), (3,4,5), (1,3,5)]
colors, case, cycle = Pair(X, Y).solve(4)
print(colors, case, cycle)
```

The argument of `solve` is the corner shared by the two sides to be crossed at the opening. Its color is 1 and the other two colors are 0. The entries in the cycle index the concatenation of X and Y, counting from zero and omitting the repeated first node at the end. The checker validates the input polygons, branch condition and ear degrees. It verifies the coloring by direct connectivity searches and follows the unique dual cycle, checking the visits and turn. Input validation here favors transparent checks over the linear running time of the construction on adjacency lists.

## The example on 24 sites

The final check uses `example24.json`. In addition to X and Y, it gives the original site and triangle numbers in the companion paper *Blocked triangles in projections of convex three-polytopes and prescribed paths through tetrahedra*. The solver returns cycle lengths 39, 41 and 39. The script checks the singletons and omissions for the three turns as well as the colors in the drawing.

The sphere is the plane dual of record 548, counting from one, of `nonham44m4.pc` from Brendan D. McKay's [plane graph collection](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html). The [original data](https://users.cecs.anu.edu.au/~bdm/data/) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The record was dualized, relabeled in the companion paper and renumbered here in boundary order.
