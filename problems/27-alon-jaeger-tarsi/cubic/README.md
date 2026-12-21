# Cubic conditions and nowhere-zero vectors in dimension twenty-five

The paper proves affine avoidance over F₅ through dimension 25. The checks below cover the new computations. The proof also uses earlier results with their own source packages and verification records.

Run from this directory or from the archive's `anc` directory. The Python checks need Python 3.10 or newer and only the standard library. Use a C++17 compiler for the finite searches.

```sh
set -eu
build=$(mktemp -d)
python3 -IB profiles.py
python3 -IB check.py
python3 -IB matrix.py
for file in three small eight cubics ten
do
  c++ -O3 -std=c++17 -Wall -Wextra -pedantic "$file.cpp" -o "$build/$file"
  "$build/$file"
done
```

- `profiles.py` enumerates 9,582 candidates satisfying the projection and prefix conditions, allowing unused weight or directions. Some violate other necessary conditions. `three.cpp` checks the three-row coefficient test on all 61,160 enumerated configurations.
- `small.cpp` computes bilinear ranks on seven columns, first variations on eight and height conditions on nine. `eight.cpp` checks 75,980,800 conditional fibres for the four-unit case, using two four-element lists. Every maximum fraction is below one quarter.
- `cubics.cpp` checks the shortened systems on nine units. It checks the rank of the polar form if a unit vanishes, then tests the common linear conditions and extension points when all nine remain. The three collinear double positions require the extra derivative conditions in the paper. The four surviving planes in the independent case each give three relations supported on six units.
- `ten.cpp` checks the projection on ten units and two noncoloops. The maximum number of points allowed by the first three degrees is 110. Normalizing each projective point by its first nonzero entry, the degree-four condition leaves 1,108 planes. Exactly 328 pass the subset rank bound. The two coefficients never vanish simultaneously on any of these spaces.
- `check.py` reads the five JSON tables of signed multipliers. It uses exact dot-product counts. The five lower bounds are 8, 10, 1,053, 271 and 116 solutions on their respective prescribed lists. No optimizer is required.
- `matrix.py` tests witnesses on the original input and output coordinates. It uses all 480 invertible matrices of order two, 12,000 translated affine cases, a negative control over F₃, and 16 reproducible matrices of order 25 in both homogeneous and affine tests. These examples exercise the transfer separately from the proof for all inputs.

## Lean 4

Use Lean 4.19.0. The first four modules use only the standard distribution. The final two use mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`, with the library and its dependencies on the Lean search path. Run the following in a disposable copy of this directory.

```sh
set -eu
python3 -IB emit.py | cmp - Inputs.lean
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for name in Types Inputs Transform Verify Equations Excess
do
  lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
```

`Verify.lean` uses the Lean kernel on the packed integer transform and prints the axiom dependencies for each numerator and the final inequalities. `Equations.lean` proves the five-vertex triangle identity and scalar equations in characteristic five. `Excess.lean` proves that a nonzero coefficient table of degree at most seven, with exponents below five and the stated annihilating directions, has a monomial of excess at most one.

The geometric reductions, derivation of the coefficient constraints, projective enumerations, and identification of the packed computation with the character sums are outside Lean. The affine equivalence and a general trace implication were separately formalized in the earlier papers. No proof here uses a placeholder, native decision or a problem-specific axiom.
