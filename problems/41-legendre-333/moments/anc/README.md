# Checking the fourth-moment example

The question at length 333 remains open. This directory supplies data for a result about a relaxation of the problem. Its sign pair fails 172 of the 332 nonzero shifts.

Use Python 3.10 or later with assertions enabled, from this directory. Both commands take seconds to minutes on a single CPU. Neither needs an optimization package, a prebuilt table, or a network connection.

```sh
python3 -B check.py
python3 -B independent.py
```

The lines in [signs.txt](signs.txt) each give 333 signs in order, beginning at zero. They encode the [previously published test pair](https://github.com/nazeeh111/open-mathematics/blob/3a0977f767e905c4c742502608584454e3917c46/problems/41-legendre-333/evidence/witnesses/trivial.json). The first program computes the correlations using both sign products and directed differences. It checks the sums, individual multiplier groups, proper compressions and nonunit lags before using the signs.

The paper uses eighteen labels, consisting of the two input words read at nine common changes of step. At each nonzero frequency, square the magnitude of each Fourier value to get its power, then take the mean of the squares of these powers. The maximum lies strictly between 217720 and 217721, below the limit 223112 in the degree-four test. The sum of the two original powers at frequency 23 lies strictly between 1700 and 1701. A word in a solution has power at most 668. The argument in the paper explains why the degree-four relaxation permits this distribution and why an extension to degree six would detect the excess.

| Calculation | First verifier | Second verifier |
|---|---|---|
| Fourier bounds | Correlation polynomial and cosines | Sign sums with sines and cosines |
| Bound for π | Machin's formula | Arctangents of 1/2 and 1/3 |
| Rank calculation | Rows modulo 1999 | Rescaled columns modulo 3331 |
| Omitted vertex | 2 | 37 |
| Ranks | 16, 18, 630 | 16, 18, 630 |

The first verifier also checks the rounding in the figure and the determinant 758 in its row and column order. The two scripts do not import each other. All error enclosures use integer and rational arithmetic.

The theorem for arbitrary odd lengths is proved on paper. The companion Lean file [MomentCoupling.lean](https://github.com/nazeeh111/open-mathematics/blob/research/legendre-333/problems/41-legendre-333/lean/MomentCoupling.lean) covers the stated block inequalities, the null-vector implication and the final scalar contradiction. The finite computations and the Fourier and interpolation arguments remain separate.
