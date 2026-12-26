# Combining columns and nowhere-zero vectors in dimension twenty-six

The paper concerns invertible matrices of order at most 26 over F₅ with one value forbidden at each input and output coordinate. In particular all forbidden values may be zero.

## Reproduction

From this directory or the `anc` directory of the source archive run

```sh
python3 -IB replay.py
```

Use Python 3.10 or later and a C++17 compiler named `c++`. There are no third-party Python dependencies. Executables are built in a temporary directory. The driver runs the two Python checks, then builds and runs all six C++ programs and compares every row with `tables.txt`. The programs generate their own inputs. The tables are regression checks. Search coverage is explained in the paper. An interrupted run does not verify any unfinished calculation.

* `profiles.py` counts 22,552 profiles before the geometric tests, keeping multiplicities and the projection parameters. Passing a numerical test alone does not establish realizability.
* `matrix.py` exercises the affine transfer on all 480 invertible matrices of order two with all 25 translated output offsets. It detects an invertible ternary obstruction. At order 26 it tests both homogeneous and affine witnesses on 32 reproducible matrices and checks rejection of a deliberately forbidden input entry.
* `ranks.cpp` computes the dimensions of the restricted monomial ideals and the multiplication ranks with one or two residual rows. The first column records the number of zero columns in the first two lines and otherwise the multiplicities of the six projective points.
* `extension.cpp` and `space.cpp` check the extension of nine projected points to ten. Their rows give the number of classes, successes by trial number, and failures. `norm.h` implements the shared polynomial multiplication and elimination. `frames.h` enumerates plane supports and multiplicities.
* `heights.cpp` projects from a unit, enumerates the three weighted cases, then computes first variations of the top coefficient. After the weights and total, the next four counts give ranks four through seven before an identification. The last gives rank-seven successes allowing one triple identification.
* `eleven.cpp` checks the restricted eleven-unit products. Each row gives the number of unit positions kept, configurations tested, constant passes, projective points tested and passing, four-spaces, maximum four-spaces at one configuration and final polynomial passes. In the row with eleven positions, all 1,037 final passes violate the subset rank bound.
* `lines.cpp` verifies the twelve- and thirteen-unit conditions. The entries are unit count, visits, constant and quadratic-rank passes, projective points tested, largest passing set, visits with enough points, visits rejected by one line, and visits rejected by the joint test. The last two sum to the preceding count. Intermediate rank counts use the particular representatives in `frames.h`. A different projective normalization can change the ranks of individual quadratics even though simultaneous vanishing is invariant.

## Lean 4

The files use Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With that library and its dependencies on the Lean search path, run

```sh
set -eu
for f in Bounds Combine Lower
do
  lean -j1 -DwarningAsError=true "$f.lean"
done
```

`Bounds.lean` needs only the standard distribution. It proves numerical implications used in the projections and correction arguments. `Combine.lean` verifies the indeterminate substitution, a retraction and consequent injectivity, preservation of nonmembership in the ideal of the equations, and the implication for the forbidden monomial ideal. `Lower.lean` proves two characteristic-five identities in the derivative argument. The files print their axiom dependencies. Neither the projective enumerations nor the geometric reductions nor the complete theorem at five are formalized here. The separate homogeneous-to-affine equivalence was formalized in the earlier paper on pivots.
