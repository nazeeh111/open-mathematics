# Hamiltonian tetrahedralizations and forests

[Article](../blue-forests.pdf) · [LaTeX](../blue-forests.tex) · [Standalone arXiv source](../blue-forests-arxiv.tar.gz) · [Formal verification](LEAN.md)

Start with the **true edge graph** of a convex three-polytope. Assume removing any four sites leaves it connected and it has at least six sites. From one site delete its entire neighborhood through distance two, including the site. If the remaining graph contains no cycle, Theorem 1.1 gives a vertex-only tetrahedralization and a walk through each tetrahedron once. Figure 11 shows how the original radius can be arbitrarily large.

Theorem 1.2 prescribes any two new lateral faces after strict stacking on **any triangular facet**. This makes the result usable at a triangular section. Section 9 also lets the first step from the center cross a polygonal facet. The general [TOPP 29 question](https://topp.openproblem.net/p29) remains open.

## Reproduce the checks

Run in a copy of this directory with Python 3.10 or later and a C++17 compiler. The checks use only their standard libraries and local source files. Python assertions must be enabled.

```sh
python3 -B check.py
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic independent.cpp -o independent
./independent
python3 -B seventeen.py
python3 -B example.py
python3 -B family.py
```

The first two commands that run checkers start from different representations. [check.py](check.py) contracts the matching edges computed by [tracks.py](tracks.py), constructs the exposed triangles in [disks.py](disks.py) and checks orientation bounds. [independent.cpp](independent.cpp) uses disjoint sets and obtains the omission options from two-colorings of the vertices of each disk. Neither calculation reads a precomputed list of passing cases. [crosscheck.py](crosscheck.py) compares the Lean input lists and route numbering with the reconstructed data.

| Calculation | Outcome |
| --- | ---: |
| Child tables at lengths 3 and 4 | 24 and 11 |
| Tables after adding successive strips | 825 |
| Labelled edges | 99,000 |
| Deficient choices of a table and final strip | 540 |
| Tables that can reach a deficient choice | 266 |
| Minimal child and safe tables | 229 and 203 |
| Minimal prefix records | 829 |
| Starts and one-letter extensions | 382,873 |
| Distinct exposed shapes | 379 |
| Visits to a shape with a given hidden table or completed end | 1,850 |
| Final requests requiring the test with two omissions | 24 |
| Largest disk in that test | 29 triangles |
| Opening products with one and two blue sites | 142 and 75,718 |
| Tests using a red coning vertex | 32,205 |

Table 2 counts a request once for each exposed shape and hidden table. One visit can carry more than one request. The C++ column for further checks includes completed visits going to the two-omission test. Subtract 0, 14, 2, 6 and 2 at the five depths to recover the continuing visits in Table 2. The test would fail if any hidden case needed another exposure at depth five.

## Exact examples

* [seventeen.py](seventeen.py) checks the input in Figure 1, all four-site deletions, both choices of diagonal and the stacking inequalities. It prints the actual orders. The negative cycle test concerns a single fixed mesh. Changing the diagonal gives a cycle.
* [example.py](example.py) recovers a 44-vertex polytope of true radius four with six quadrilaterals. It verifies a 79-cell traversal using integer determinants.
* [family.py](family.py) checks heights one through three of Proposition 10.1 by plane face incidences, tree paths and explicit apex orders. The proof for every height uses the graph argument in the article and Steinitz's theorem.
