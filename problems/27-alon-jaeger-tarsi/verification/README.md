# Checks for Two bases and one more factor in characteristic five

The mathematical argument is in [the paper](https://github.com/nazeeh111/open-mathematics/tree/main/problems/27-alon-jaeger-tarsi). The [proof review](https://github.com/nazeeh111/open-mathematics/blob/main/problems/27-alon-jaeger-tarsi/verification.md) gives the exact versions and credit for [Wang and Yang](https://hexagonmath.org/pdf/2612.08926v1) and [Jafari](https://hexagonmath.org/pdf/2612.04439v1). The computations below are independent tests. No finite search is used as a replacement for a universal quantifier in the paper.

## Exact replay

Use Python 3.11 or newer in this directory, or in `anc/` in the source archive. Standard library only. The replay needs no network, downloaded paper source or external algebra system.

```sh
python3 -IB replay.py
```

The driver runs each computation in a fresh isolated interpreter with assertions enabled. It compares all 15 outputs to [expected.txt](expected.txt) and stops on differences or subprocess failures. All field operations, ranks, polynomial products and comparisons use exact arithmetic. The random samples use fixed seeds. These tests cover the following claims and boundaries.

| Computation | Test |
|---|---|
| [Spaces](check_spaces.py) | Constructs central spaces by products with spanning complements. Tests 2,984 scalar spaces and 17,502 single-copy maps, including ordinary and relative differentials, saturation and the equality case. |
| [Parameters](check_parameters.py) | Checks all 15,625 binary quintics, the three-parameter annihilator, signs in the relative recursion and a lift in rank four. |
| [Algebra](check_algebra.py) | Checks the parameter conversion and exterior signs in 4,096 cases, and expansion of a spare difference in 29,400 patterns. |
| [Lift](check_lift.py) | Starts with a nonboundary class on the inside list. A residual that is nonexact there becomes exact after an added difference. Tests all 3,906 hyperplanes in rank six and the 57-term closed lift. These calculations share [support code](check_support.py). |
| [Fields](check_fields.py) | Checks all 11,964 invertible order-two matrices and all 806,016 matrix–target pairs over fields of orders 4, 5, 7, 8 and 9. For prime orders 5 and 7, it compares 266,880 admissible multiplicity choices with indicator sums. There are odd-dimensional tests and a negative control over F₃. |
| [Reductions](check_reductions.py) | Tests actual polynomial division on permitted coordinate grids in dimensions 4, 8 and 9 over the respective fields. |
| [Dense matrices](check_dense.py) | Checks explicit matrices $I+uv^T$ at 12 orders from 2 to 101. Recomputes a permanent and a signed sum of binary choices, reconstructs witnesses and tests both input and output exclusions under 26 offset choices per order. |
| [Small lists](check_five.py) | Enumerates 26 normalized affine systems in rank one and 173,651 in rank two. A rank-four list has a rank-five dual with a selected coefficient of two and all 3,125 targets reachable. |
| [Surplus and moments](check_surplus.py) | Checks the fourth-moment comparison on covers, all five direct power inequalities, homogenization and 143,098 projections. Tests 7,944,217 normalized offset assignments. |
| [Proper powers](check_powers.py) | Checks 2,155 plane basis pairs over seven extension fields. All are injective at degree $q-4$. Exactly 1,886 have a kernel at $q-3$. Tests the Frobenius twist, mixed derivatives, affine evaluation and some rank-three cases. |
| [Dual products](check_dual.py) | Compares direct truncated multiplication and an independent dual column expansion on 55,648 normalized lists over F₅ through rank three and F₂₅ through rank two. Also checks the six-form obstruction, including all 21 admissible dual exponent arrays. |
| [Extra copies](check_copies.py) | Over F₂₅ with truncation at **five**, checks 114,590 multinomial comparisons and 500 seeded rank-three examples. In 74 of 3,274 plane lists the original central space gives no witness. Adding a copy and replacing it succeeds. |
| [Interpolation](check_interpolation.py) | Tests 7,672 normalized affine plane cases over F₄, F₇ and F₈. The auxiliary example over F₂ tests a higher cohomology row and lies outside the matrix theorem. |
| [Affine span](check_span.py) | Exhibits $n+1$ affinely independent witnesses in dense examples at orders 2, 3, 15, 27, 28, 50 and 101. Each is checked by direct matrix multiplication. The transcript gives the 29 witnesses for the order-28 zero-offset example. |
| [Trace](check_trace.py) | At field order 25 the sharp trace example has 200 allowed points. Evaluation ranks are 55 through degree nine and 65 through degree ten, where there are 66 monomials. Six further choices of forbidden sets are tested. |

In the order-two matrix check, write $u=x-a$ and $c=Aa-b$. All offset pairs with a given $c$ give exactly the same question for $u$. The tests over all targets thus cover every offset pair. In the list enumerations, scaling a normal also scales its forbidden value. A change of basis sends an included basis to coordinate vectors. The counts use these normalizations. Different representatives can still yield equivalent matroids.

## Lean 4

Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` are used. From the repository's sibling [formal project](https://github.com/nazeeh111/open-mathematics/tree/main/problems/27-alon-jaeger-tarsi/formal), once its pinned dependencies are available, run

```sh
lake env python3 -IB ../verification/lean_replay.py /path/to/new-output-directory
```

Alternatively, with the pinned Lean compiler on `PATH` and the compiled mathlib and its dependencies on `LEAN_PATH`, run `python3 -IB lean_replay.py /path/to/new-output-directory` from this directory. The [driver](lean_replay.py) creates the specified directory, builds all eight modules in order with warnings as errors, and checks 14 printed axiom reports. Each allows only `propext`, `Classical.choice` and `Quot.sound`. No extra postulate, skipped proof, native evaluation axiom or problem-specific axiom is used.

| Files | Verified conclusion |
|---|---|
| [Transpose](Transpose.lean) | The squarefree coefficient after transposition equals the selected column coefficient times the product of row factorials, over any field. |
| [BinaryGrid](BinaryGrid.lean) and [MatrixTest](MatrixTest.lean) | Given an explicit nonzero top coefficient on $4r$ copies, the subset sums hit every target over F₅. Three switches per original column plus one baseline give nonzero coefficients. For $[-A\mid I]$ the conclusions `affine` and `homogeneous` use `Matrix.mulVec`. |
| [Truncation](Truncation.lean) and [Duality](Duality.lean) | Over any field of characteristic five, a selected column product for $[-A\mid I]$ certifies nonvanishing of the product of the coordinate variables and the rows of a rectangular $A$ modulo fifth powers. An additional row is allowed. The proof works by coefficient tests, substitutions and polynomial identities. |
| [Replacement](Replacement.lean) | If the selected product uses the temporary copy, a nonzero coefficient can be retained by using an unused original position whenever their span contains that copy. Also checks the deficiency and excess inequalities after clearing denominators. |
| [Moments](Moments.lean) and [Sector](Sector.lean) | The scaled integer moment conditions imply the cover-size lower bound. Its conjunction with the Fourier inequality and hypothetical small size is impossible for every prime at least seven. |

The implication from a nonzero coefficient is a certificate checker. The general existence of a successful selection, Wang and Yang's cohomological estimate, Jafari's results, the full counting argument, and the assembly of the graded theorem are written proofs. The new files do not provide an end-to-end Lean proof at five. The earlier [70-module development](https://github.com/nazeeh111/open-mathematics/blob/main/problems/27-alon-jaeger-tarsi/formal/README.md) proves the full affine and homogeneous conclusions outside field order five under the original matrix hypotheses.

## Paper and archive

The source archive contains `graded.tex` at its root and the contents of this directory in `anc/`. Three passes of `pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape graded.tex` give the referenced paper. The repository's [packager](https://github.com/nazeeh111/open-mathematics/blob/main/problems/27-alon-jaeger-tarsi/package_graded.py) recreates the archive from an explicit file list. The cited preprints remain at their source locations.
