# Subcodes of dimensions two and three in order eighteen

[Small supports and restricted grids in the Alon–Jaeger–Tarsi problem](../supports.pdf) · [LaTeX](../supports.tex) · [Source archive](../supports-arxiv.zip) · [Verification scope](../verification.md)

Let C be the graph of an invertible 18 by 18 matrix over F₅. Suppose no word of C has full support. Its minimum distance is nine or ten. The second generalized weight lies between 13 and 15, the third between 14 and 17. Write N₂ for the number of pencils on at most 15 positions and N₃ for the number of three-dimensional subcodes on at most 17 positions. The first row in each group needs only the distance shown at the top of its column. Later rows impose the displayed additional lower bound on the generalized weight.

| Count | Assumption | Distance 9 | Distance 10 |
|---|---|---:|---:|
| N₂ | d₂ ≥ 13 | 155,004 | 164,441 |
| N₂ | d₂ ≥ 14 | 690,595 | 812,845 |
| N₂ | d₂ ≥ 15 | 8,418,366 | 5,901,460 |
| N₃ | d₃ ≥ 14 | 4,416 | 7,658 |
| N₃ | d₃ ≥ 15 | 9,520 | 22,778 |
| N₃ | d₃ ≥ 16 | 19,047 | 52,703 |
| N₃ | d₃ ≥ 17 | 32,494 | 168,134 |

These are necessary conditions on a single matrix. They do not establish the existence or impossibility of such a matrix.

## From the matrix to the count

1. The generator columns form two bases. A word evaluates a functional on the columns, so a full-weight word is exactly a solution to the matrix problem. Sections 2–4 use the [order-seventeen theorem](../nowhere-zero.pdf) and its intermediate cover bounds to restrict low weights, circuits and their intersections. The support of a weight-nine word consists of nine independent columns.
2. A two-dimensional subcode has six projective words. If its support has size s, the nonzero columns restricted to the subcode fall into six direction classes. Their sizes sum to s. Subtracting the class sizes from s gives the six weights. Sections 5 and 6 use the actual columns, affine lines and contractions to exclude s below thirteen. Section 7 bounds the number of columns in proper subspaces.
3. For g from nine through twelve, join two projective words of weight g when the union of their supports has size at most fifteen. An independent set of this graph gives a packing of subsets of the 36 positions. The graph inequality in Section 8 converts the packing bound into a lower bound on the number of edges. Every edge spans one two-dimensional subcode. Its six weights bound the total contribution of that subcode, even when it contains edges at several weights.
4. The integer multipliers combine this inequality with the split MacWilliams equations, the fixed weight margins and bounds on five-circuits. The resulting count is a lower bound under the failure hypothesis. It does not enumerate matrices.
5. Section 9 tracks the intersection size of two word supports. Averaging products of signed differences of membership indicators gives the positive kernels in equation (9). Two distinct pencils through a projective word span a unique three-dimensional subcode. Removing all but one pencil per small three-dimensional subcode permits a packing bound on the survivors. The 31 lines of a projective plane account for the excess in equation (14).

## Reproduce the arithmetic

From the parent problem directory or the extracted archive’s `anc` directory, with Python 3.11 or later and assertions enabled, run

~~~sh
python3 -I -B pencils/replay.py
python3 -I -B pencils/audit.py
python3 -I -B pencils/incidence.py
python3 -I -B pencils/incidence_audit.py
~~~

Each `pencil*.json` file contains 19 row multipliers including a leading zero, 171 upper triangular transform multipliers in lexicographic order, and a list of triples giving the word weight, the integer parameter of the graph inequality and its nonnegative multiplier. The common scale is 10⁴⁰. The distance-eleven certificate has no graph terms. The programs use exact integers and require no solver.

[Replay](replay.py) works in the upper triangle and enumerates sorted direction counts. [Audit](audit.py) uses ordered cells, multiplies character polynomials and checks ordered projective weights. It also checks the affine line counts and the balancing alphabets of Section 10.

The names `supportR-D-L.json` encode subcode dimension R, minimum distance D and assumed lower bound L on the corresponding generalized weight. The scale is 10⁴⁶. Each contains the row and transform multipliers, triples for the integer tangent inequalities (positive index) or the kernel inequalities (negative index), triples pricing pencil incidences and triples for the signed point corrections. For dimension two the last two lists are empty.

[Incidence replay](incidence.py) uses fractions and direct binomial counts. [Separate audit](incidence_audit.py) clears denominators and samples the members of each ordered pair, enumerates all ordered projective weights and tests the line corrections with pencil support sizes. Neither program solves a linear program.

The ancillary readme gives the commands for the [Lean](../lean/Pencils.lean) [calculations](../lean/Eleven.lean). The [additional calculation](../lean/Incidence.lean) covers the unconditional rows of Table 2. These check numerical propositions. The geometric, extremal and Fourier arguments are proved in the paper.
