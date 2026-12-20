# Residues on triangles and quartic forms in the Alon–Jaeger–Tarsi problem

Nazeeh Abdul-Hadi

The paper excludes blocking lists with nonpositive proper surplus at rank 9 and length 21, and rank 14 and length 30. It proves avoidance with one extra form through rank 19 by reducing to five groups of four and excluding a quartic identity. The matrix theorem through order 23 remains the latest matrix bound in this paper.

## Replay

Run three passes of pdfLaTeX with shell escape disabled on the standalone file `residues.tex`. The remaining files are ancillary. Run the checks here, or in `anc` after extracting the archive. Use Python 3.11 or later, a C++17 compiler and Lean 4.19.0 with Std.

~~~sh
python3 -IB support.py
python3 -IB grid.py
python3 -IB instances.py
python3 -IB quartic.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror nine.cpp -o nine
./nine
c++ -std=c++17 -O3 -Wall -Wextra -Werror core.cpp -o core
./core
lean -j1 -DwarningAsError=true Arithmetic.lean
~~~

* `support.py` uses the supplied integer multipliers in `rainbow.json`. It reconstructs all character sums, verifies sign conditions, and checks the residual minimum and positive bounds for all three active ranks. The ordinary test has numerator 25967313867443535800. For the active-position test expect 30 classes on each side and numerators 6999493339614438676, 11360202977599171348 and 22411252993906314644.
* `grid.py` gives 3, 0, 1 for the three array coefficients. The separate coverage check computes the reachable values of three row sums and two column sums. All 128 list patterns reach all 3,125 targets.
* `instances.py` constructs one example of each of the two list types, starting with coordinates and rows of an invertible matrix. It certifies proper surplus by partitioning all 1,330 and 435 sublists of the appropriate size, respectively. It tests witnesses on every original coordinate, output coordinate and additional label. These examples check the formulation independently of the general proof.
* `nine.cpp` extends the search in `pivots/four.cpp` in the preceding paper. Of 175,976 configurations, 47,980 have vanishing square coefficient. All 732 exceptional ninth points are excluded by the tests with two copies of the ninth linear form.
* `core.cpp` checks the degree-four annihilator on the nine-label configuration. Of the 8,992 normalized completions, 74 remain up to the specified operations. Each gives rank 117 for multiplication on the 120 monomials remaining after the six coordinate fourth powers are removed.
* `quartic.py` verifies the coefficient formula in twenty independent variables on every one of 8,855 monomials, and reproduces the last three rows of the rank bound.
* `Arithmetic.lean` checks the last scalar inequalities using the residual constants, the projection inequalities at rank 14, the three sums over 625 arrays, the quartic rank table and the last numerical contradiction. The kernel checks use no problem-specific axioms. The geometric estimates, construction of the residuals, complex argument and avoidance theorems are written proofs.
