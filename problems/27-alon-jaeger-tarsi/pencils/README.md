# Two-dimensional subcodes in order eighteen

[Small supports and restricted grids in the Alon–Jaeger–Tarsi problem](../supports.pdf) · [LaTeX](../supports.tex) · [Source archive](../supports-arxiv.zip) · [Verification scope](../verification.md)

Let C be the graph of an invertible 18 by 18 matrix over F₅. Suppose no word of C has full support. Its minimum distance is nine or ten. At least **7,554 distinct two-dimensional subcodes** have support of size 13, 14 or 15. If the minimum distance is ten the lower bound is **7,622**. No two-dimensional subcode has smaller support. These are necessary conditions for a counterexample. The existence of a matrix satisfying them and the failure hypothesis remains unresolved.

## From the matrix to the count

1. The generator columns form two bases. A word evaluates a functional on the columns, so a full-weight word is exactly a solution to the matrix problem. Sections 2–4 use the [order-seventeen theorem](../nowhere-zero.pdf) and its intermediate cover bounds to restrict low weights, circuits and their intersections. The support of a weight-nine word consists of nine independent columns.
2. A two-dimensional subcode has six projective words. If its support has size s, the nonzero columns restricted to the subcode fall into six direction classes. Their sizes sum to s. Subtracting the class sizes from s gives the six weights. Sections 5 and 6 use the actual columns, affine lines and contractions to exclude s below thirteen. Section 7 bounds the number of columns in proper subspaces.
3. For g from nine through twelve, join two projective words of weight g when the union of their supports has size at most fifteen. An independent set of this graph gives a packing of subsets of the 36 positions. The graph inequality in Section 8 converts the packing bound into a lower bound on the number of edges. Every edge spans one two-dimensional subcode. Its six weights bound the total contribution of that subcode, even when it contains edges at several weights.
4. The integer multipliers combine this inequality with the split MacWilliams equations, the fixed weight margins and bounds on five-circuits. The resulting count is a lower bound under the failure hypothesis. It does not enumerate matrices.

## Reproduce the arithmetic

From the parent problem directory or the extracted archive’s `anc` directory, with Python 3.11 or later and assertions enabled, run

~~~sh
python3 -I -B pencils/replay.py
python3 -I -B pencils/audit.py
~~~

Each JSON file contains 19 row multipliers including a leading zero, 171 upper triangular transform multipliers in lexicographic order, and a list of triples giving the word weight, the integer parameter of the graph inequality and its nonnegative multiplier. The common scale is 10⁴⁰. The distance-eleven certificate has no graph terms. The programs use exact integers and require no solver.

[Replay](replay.py) works in the upper triangle and enumerates sorted direction counts. [Audit](audit.py) uses ordered cells, multiplies character polynomials and checks ordered projective weights. It also checks the affine line counts and the balancing alphabets of Section 9. The ancillary readme gives the commands for the [Lean](../lean/Pencils.lean) [calculations](../lean/Eleven.lean). They check numerical propositions. The geometric, extremal and Fourier arguments are proved in the paper.
