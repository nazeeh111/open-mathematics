# Canceling adjacent contacts

The accompanying article studies an exterior path whose two contacts are on one ear of a vertex cap. Its replacement uses the other two faces. This folder contains independent checks of the finite claims and geometric examples. The arguments for arbitrary cap sizes and edge stars are in the article.

Run from this directory with Python 3.10 or later and the standard library. The scripts need assertions enabled. They read no external data. A separate Lean file verifies three local steps.

```sh
python3 -B caps.py
python3 -B geometry.py
```

## Cap assignments

`caps.py` generates all triangulations of a polygon on four through seven labeled sides. It leaves each side unmarked, pairs it to an unchanged contact or pairs it with another side. For each forced cycle the program designates no operation or one operation at a particular ear. A doubled edge permits cancellation. For a longer cycle the two possible switch orientations are tested independently. This covers abstract data for the cap theorem. It does not require a geometric realization of every abstract assignment.

The direct computation tries all allowed subsets of cancellations and every subset of internal diagonals. Its cell graph retains parallel links and loops. The program minimizes the number of closed components, then the number of remaining paths. It checks the closure formula and the bound on the change in path count. The output uses “positive” for the number of states with one or more designated operations. “With switch” means at least one designated operation on a cycle involving several ears. “Put back one” counts the checkerboard exceptions with such a choice.

```text
4 sides 2 triangulations
5 sides 5 triangulations
6 sides 14 triangulations
7 sides 42 triangulations
cycle free 86159
infeasible 1489
positive 21886
put back one 1253
states 107368
with switch 5408
```

## Geometry

`geometry.py` uses rational coordinates, clears denominators and computes determinant signs over the integers. It checks that all vertices are extreme. An intersection check clips all six edges of each tetrahedron against the other tetrahedron. Together with the oriented shell and exact volume, this checks the subdivisions as face-to-face meshes.

For the six-vertex example the code tests every nonempty subset of the fifteen possible cells against the prescribed star. The whole polytope still has the displayed cycle.

For the eight-vertex example, exact support tests reconstruct the three successive caps. The code checks infeasibility of the original side assignment, the replacement of two cells by three, the resulting base contacts and the eleven-cell cycle.

For the seventeen-vertex example the code starts with the stated seven points. For each insertion it searches from exponent four upward for the point on the stated ray with exactly the required strict support signs. The exponents in the output reproduce the ten choices in the article. It checks each patch and the two whole meshes and traverses the final mesh by face adjacencies.

```text
Four-sector example, only one filling. Whole-hull cycle
0123 0235 0125 0145 0134 1234
Alternating example, 10 to 11 cells. Endpoint and cycle tests passed.
Three simultaneous replacements. Exponents 4 4 4 5 5 4 5 6 4 6
Vertices 17 old cells 18 new cells 22
Six-volume 177798203/196608
Hamiltonian cycle checked on the new mesh.
```

## Lean checks

With Lean 4.19.0 and its standard library, run

```sh
lean -DwarningAsError=true PairedEars.lean
```

The theorem `cancelOrKeep` handles a designated ear in any finite triangle tree. The theorem `prism` checks both ends, the range, coverage, injectivity and every adjacency of the two-row path for any positive number of columns. The theorem `cancellation` checks the integer implication in the final counting argument. The file prints their axiom dependencies. Only standard Lean foundations occur.

These checks do not formally verify the charging argument, the geometric replacements or the entire cap theorem. The unrestricted TOPP Problem 29 remains open.
