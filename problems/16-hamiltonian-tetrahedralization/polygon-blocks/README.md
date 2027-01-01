# Hamiltonian tetrahedralizations with polygonal blocks beyond two layers

[Article](../polygon-blocks.pdf) · [LaTeX](../polygon-blocks.tex) · [Standalone arXiv source](../polygon-blocks-arxiv.tar.gz)

Begin with the true edge graph of a convex three-polytope. Assume it is five-connected. Delete the vertices within distance two of one vertex. At every remaining block of order at least four, count how many neighbors each block vertex has **outside that block in the original graph**. If all counts are at least three, Theorem 1.1 gives a tetrahedralization using only the original vertices, with a path visiting all tetrahedra once across whole triangular faces.

Theorem 1.2 allows the first step to cross a facet and the second to follow a true edge. After strict stacking on any triangular facet, it prescribes two of the three new facets as end faces. The tetrahedralization may depend on the selected pair. Corollary 8.1 uses these contacts to replace a visit at a triangular section. The [general problem](https://topp.openproblem.net/p29) remains open here.

## Reproduce the calculations

Use Python 3.10 or later with assertions enabled, a C++17 compiler such as Clang or GCC and Lean 4.19.0. Work in a copy of this directory with sibling directories [blue-forests](../blue-forests) and [blue-cacti](../blue-cacti). Both Python programs that import the companions also accept the paths to those two directories as their first and second arguments. The version used for the paper is pinned at [b9808432](https://github.com/nazeeh111/open-mathematics/tree/b9808432bdcf93879cab9913694ef002c5f1e184/problems/16-hamiltonian-tetrahedralization).

```sh
python3 -B emit.py > tables.txt
python3 -B short.py
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror sectors.cpp -o sectors
./sectors < tables.txt
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror arms2.cpp -o arms2
./arms2 < tables.txt
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror sectors2.cpp -o sectors2
./sectors2 < tables.txt
python3 -B example.py
lean -t0 -s 40000 -j1 -DwarningAsError=true PolygonCuts.lean
```

The common input gives the six-port order, the 286 bridge tables and the 121 triangle tables from [the cactus calculation](../blue-cacti/mixedbases.txt), then 33 bounds for pure arms with three or more stations and five bounds for two stations. To replay the earlier bridge and triangle results themselves, follow the separate instructions for [forests](../blue-forests/README.md) and [triangular cacti](../blue-cacti/README.md).

* [emit.py](emit.py) regenerates the pure arms using simultaneous blocking tests with up to two nonadjacent omissions. [short.py](short.py) tests the four small quadrilaterals by picking the unused side of each non-omitted triangle.
* [sectors.cpp](sectors.cpp) builds the prefix tables and the seven-port calculation. It uses union-find to detect closed paths. [arms2.cpp](arms2.cpp) checks both the 33 and the five pure profiles and the small quadrilaterals independently by coloring the sites in two colors. [sectors2.cpp](sectors2.cpp) independently computes products by pairing the remaining ends of the paths. Both implementations check actual table inclusion and the opening requests. They share the earlier bridge and triangle lists.
* [PolygonCuts.lean](PolygonCuts.lean) proves the choice of a diagonal with a suitable side or middle arm, or the alternative that all arms are short and the block is a fan. It also checks reflection of the exceptional pairings and the counting implication at five spokes. The five axiom reports use at most propositional extensionality, quotient soundness and classical choice. The Lean scope excludes construction of these combinatorial data from a polytope, the geometric arguments, the exhaustive table calculations and the general theorem.

| Test | Result |
| --- | ---: |
| Minimal mixed arm tables of weight at least two | 724 |
| Combined arm tables with and without the short pure arms | 503 and 681 |
| Sector family sizes through stability | 525, 1,745, 1,895, 1,899, 1,899 |
| Tables by type of side at a root diagonal | 10, 813, 1,132, 1,265, 323 |
| Prefixes for a fan of short arms | 190 |
| Fan tests, including two repairs and two reflected cases | 9,500 |
| Side opening tables | 701 |
| Pairs of tables at an interior opening | 3,226,656 |

## Integer example

[example.py](example.py) checks all supporting signs and incidences on 81 vertices. It recovers 228 edges and 149 facets, including four quadrilaterals and an octagon. Every center leaves a four-cycle beyond two steps even if the first step crosses a facet. The script checks the 153-cell cone at the red site `r(1)`, its full traversal, all shared faces and the sum of the volume determinants. It independently verifies five-connectivity in the example by computing five internally vertex-disjoint paths for each nonadjacent pair involving one of five anchor sites. At least one anchor survives any four vertex deletions. Proposition 9.1 treats the entire family.
