# Rational 48-product baseline

Jean-Guillaume Dumas, Clément Pernet, and Alexandre Sedoglavic, [A non-commutative algorithm for multiplying 4×4 matrices using 48 non-complex multiplications](https://arxiv.org/abs/2506.13242).

The authors publish the [left](https://raw.githubusercontent.com/jgdumas/Fast-Matrix-Multiplication/main/FMM-plinopt-codegen/data/4x4x4_48_rational_L.sms), [right](https://raw.githubusercontent.com/jgdumas/Fast-Matrix-Multiplication/main/FMM-plinopt-codegen/data/4x4x4_48_rational_R.sms), and [postprocessing](https://raw.githubusercontent.com/jgdumas/Fast-Matrix-Multiplication/main/FMM-plinopt-codegen/data/4x4x4_48_rational_P.sms) SMS coefficient matrices. For product slot (s), the vectors in `baseline48.json` are row (s) of (L), row (s) of (R), and column (s) of (P), respectively. The coordinate order for all three vectors is row-major. Integers are JSON numbers and nonintegral rationals are exact numerator/denominator strings.

An exact integer check multiplied every vector coordinate by 8, summed products across the 48 slots, and compared all 4,096 tensor coefficients with the correspondingly scaled 4×4 matrix-multiplication tensor. All comparisons passed.
