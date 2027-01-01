# Hamiltonian tetrahedralizations with triangular cacti beyond two layers

[Article](../blue-cacti.pdf) · [LaTeX](../blue-cacti.tex) · [Standalone arXiv source](../blue-cacti-arxiv.tar.gz) · [Companion forest proof](../blue-forests.pdf)

Begin with the true vertices and edges of a convex three-polytope whose graph is five-connected. Remove a vertex and everything at distance one or two from it. If every remaining simple cycle has length three, the polytope has a tetrahedralization using its own vertices and a path through all the cells once, crossing whole triangles. The first step from the chosen vertex can even cross any facet containing it. No perturbation is used.

Theorem 1.2 also prescribes any two end faces after strict stacking on any true triangular facet, using a mesh that can depend on the pair. This permits insertion at a triangular section as explained in Section 10. The triangular cactus is part of the **input graph**. The [general problem](https://topp.openproblem.net/p29) remains open here.

## Reproduce the calculations

Use Python 3.10 or newer with assertions enabled, a C++17 compiler, and Lean 4.19.0 for the formal checks. The calculations use only standard libraries. Run in a copy of this directory with the sibling [blue-forests](../blue-forests) directory present for the Python calculation. A different path to that directory can be supplied as the sole argument to `check.py`.

```sh
python3 -B check.py
c++ -std=c++17 -O2 -Wall -Wextra -Wpedantic -Werror independent.cpp -o independent
./independent mixedbases.txt
lean -t0 -s 40000 -j1 -DwarningAsError=true TriangleOrders.lean
python3 -B example.py
```

The [primary checker](check.py) reconstructs the pure bridge cases and their chains from the companion proof before running the new checks. The explicit example is also run as part of this command. The [separate checker](independent.cpp) needs only [mixedbases.txt](mixedbases.txt). Its independent tests cover the new calculations and the bridge input tables. The terminal pure bridge chains use the companion proof and its own independent checker.

## What is verified

* [profiles.py](profiles.py) joins contact matchings, reads the two candidate lists in [mixedbases.txt](mixedbases.txt) and constructs the inverse demands. The file starts with the list sizes 286 and 121. Each integer uses bit positions of the lexicographically sorted noncrossing matching strings on the cyclic order 012543, counting the empty string as index zero. The programs verify inclusion in the lists and the closure properties used in the proof. They do not rely on the process that first found the lists.
* [wheels.py](wheels.py) verifies the local cell orders. [panels.py](panels.py) computes covers with one or two omissions, checks the necessary orientations of blocked sides, and tests adjacent gaps in a wheel of five sectors. A surviving orientation alone has no implication of geometric realizability.
* [closure.py](closure.py) checks all legal extensions of the retained prefixes and the capped openings at a red site. [paired.py](paired.py) checks the two arms at a triangular block. [inverse.py](inverse.py) exposes short hidden words when an ordinary product alone does not imply a required demand. [apertures.py](apertures.py) checks the openings at a stacked facet.
* [independent.cpp](independent.cpp) uses two-colorings of the disk sites and a disjoint-set data structure to recover the paths. It records an additional length parameter for the checks of mixed words. This accounts for the different prefix counts. Its final pure sweep prints the five method counts in Table 2.
* [TriangleOrders.lean](TriangleOrders.lean) has five axiom-free theorems checking the omission orders, both alignment constructions on either diagonal, the exterior triangles of those replacements, and the five-sector paths. These checks concern the finite lists and incidences. They leave geometric positivity, the decomposition of the sphere and the general calculation to the written argument and programs.

| Test | Outcome |
| --- | ---: |
| Minimal single-child demands at weights two and three | 199 and 122 |
| Additional comparison at weight four | 65 |
| Two pure arms, individual demands | 35,136 |
| Minimal simultaneous tables for two pure arms | 41 |
| Mixed prefix extensions in the primary checker | 923,903 |
| Mixed arm minima at weight at least two | 724 |
| Pairs of mixed arms including their columns | 942,775 |
| One pure arm before expanding lengths | 23,168 |
| Products needing an additional test | 424 |
| Expanded choices of lengths and flags | 680 |
| Unresolved demands before exposing the mixed arm | 52 |
| Distinct records in the ensuing check | 34 |
| Maximum number of further bridge exposures | 2 |
| Capped tests at a red site | 40,180 + 17,424 + 5 |
| Openings at a single blue site or a blue bridge | 191 and 135,520 |
| Opening on a blue triangle | 53,157,376 |
| Opening along the side of a blue triangle | 54,867,424 |

## An exact example

[example.py](example.py) constructs all 42 integer sites of Figure 1 and recovers the 76 supporting facets, including four quadrilaterals. It checks the 116 true edges, all 111,930 deletions of four vertices, the four blue triangles and the failure of the forest test at every center. The variable `order` gives a 75-cell traversal for the cone at the red site `r1`. The sixfold volumes sum to 703,944 and the smallest is 360. The example uses the same coordinates throughout.
