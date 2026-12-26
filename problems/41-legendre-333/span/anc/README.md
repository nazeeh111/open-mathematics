# Reproducing the affine dimension bound

Run from the anc directory of the source bundle. Neither program needs a
table, downloaded data, a solver, or random inputs. The checkers use
integer arithmetic. A successful run of each ends in `OK`.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic grid.cpp -o grid
./grid
python3 -B check.py
```

Use a C++17 compiler and Python 3.9 or later with assertions enabled.
The distribution was tested with Apple Clang 21 and Python 3.14.
Compile the article by running pdfLaTeX three times on `paper.tex` in
the parent directory.

## What the numbers count

The C++ program uses 0 for the rational field. Its coordinates of
normalized extra points in that case are multiplied by 12. It
enumerates all multiplicities. It uses the full grid even when only
three coordinate projections would suffice. For a given coordinate
list it groups functions by the squared distances to each other and
to zero. It restores all functions at the cyclic product test.

| Field | Planar sets | After preliminary rank test | Both norms and rank | Also both mixed sums |
| --- | ---: | ---: | ---: | ---: |
| Rational | 47 | 9 | 72 | 6 |
| 5 | 39 | 6 | 686 | 0 |
| 7 | 45 | 1 | 8 | 0 |
| 11 | 47 | 0 | 0 | 0 |
| 13 | 47 | 0 | 0 | 0 |

The six rational survivors are the six orders of the same data.
The program checks that only the transition counts (0,4,18)
could work at any given nonzero shift in the displayed order of
the triangle. Taking the shift between the first two labels is
then impossible.

The Python calculation uses plane normals in the rational case,
with residual point symmetries. It obtains nine and ten possibilities
for the triangle and the four-point trapezoid before the mixed sums,
and one and zero afterwards. The modular multiplicities have no
ordering constraints. This program uses unit and conjugation orbits,
and multiplication in the Eisenstein integers. It checks the
determinant values and the nonsquares as well.

Both computations give a necessary condition for a sign pair in
every alignment. The programs do not decide existence at length 333.
