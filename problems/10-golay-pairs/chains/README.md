# Small ternary factors of binary Golay arrays

[Preprint](chains.pdf) · [LaTeX](chains.tex) · [Self-contained arXiv source](chains-arxiv.zip) · [Records](records/) · [Formal verification](OneSite.lean)

The first theorem classifies binary outputs of **arbitrarily long products** of primitive ternary complementary pairs of weight at most 19. The factors live on lines in an integer lattice and the output occupies a rectangular box. Each side must have classical length. The conclusion includes an explicit description of the signs.

Write $H$ for the weight-two letter. Number the other letters by the data rows of [the signed catalog](../ternary/pairs.tsv), starting at one. The ordered word must consist of the following blocks, followed by a single $H$.

| Block | Digit size |
|---|---:|
| $H$ | 2 |
| $H$ then entry 1 | 10 |
| $H$ then entry 9 | 20 |
| $H$ then entry 12 | 26 |

Every digit belongs to one axis. The product of the sizes on an axis is its length. The order of multiplication may differ from the order of significance of the digits. When intermediate transformations are used, test the order after propagating them to the factors. Reversing the second row of a subproduct reverses its factor order.

If the supports of an arbitrary ternary complementary pair differ at exactly one site, the weight is **one or five**. This excludes a division by two between two $H$ factors with any nonempty intervening list of odd small factors. The paper treats additional cases of division by two. In particular **neither an ordinary small-factor product nor a whole such product divided once by two can give length 170**. There is no assumption that an arbitrary binary pair admits either representation. The unrestricted existence question stays open.

## Reproduction

Use this directory as the working directory, with Python 3.11 or later, assertions enabled and a C++17 compiler.

~~~sh
python3 -B check.py
python3 -B check.py --rerun
c++ -std=c++17 -O3 -Wall -Wextra -Werror audit/verify.cpp -o verify
./verify
python3 -B construct.py
~~~

[check.py](check.py) verifies all signed input lags, tests equality of supports under translation and reversal, computes the ranks of the difference relations modulo 101, derives the 33 reduced binary directions, and checks the saved parity matches. It then multiplies the signed factors with integral coefficients at all surviving scales, verifies the output norms and excludes cycles in all 136 oriented tiling graphs. With `--rerun` it compiles [coincide.cpp](coincide.cpp) and regenerates the full list of 368 parity matches. There are 676,256 choices before testing the relative translation. In the 24 cases with a fractional offset or scale, the common denominator must be cleared before the capacity test.

[The second traversal](audit/verify.cpp) works from the catalog. It uses the first interior site to bound positive and negative delays, checks the zero shift directly, and compares every match with the records. It restores row signs using sparse products, checks the resulting 17 signed classes and tests acyclicity by removing sinks. Its final counts are 29,805 assignments of oriented representatives and 3,749 that fit the width bound, before sign choices. These counts include the empty middle.

* [Input](records/input.txt) gives the odd letters as index, weight and two support polynomials, followed by a zero separator and the ordered list of reduced directions. All strings start at the constant term.
* [Matches](records/matches.txt) gives the middle catalog index, reversal bits for the first row and the reversal of the second row, right and left direction indices starting at zero, and the six integers $m,l,d,e,k,D$. The first five are the cleared parameters in equation (11). Divide each by the last, $D$, to recover the scale convention in equation (12).
* [Outputs](records/outputs.txt) gives counts, signed classes and maxima for the two-progression test. A row with middle weight one means that there was no middle letter. Including the unit sign cases, the ternary counts are 872 without a middle letter and 512 with a middle letter of weight five.

[construct.py](construct.py) builds the digit matrices. It checks 712 terminal sign choices with individual digits and 560 products in one, two and three dimensions. For all examples the full autocorrelation polynomial is checked by exact integer substitution separating all displacement vectors. For volumes up to 40 the script also sums the original aperiodic products at every lag. Both tests reject a deliberate one-sign error.

The finite catalog and the interval classifications enter as prior theorems. See [the catalog and tiling proofs](../ternary/) and [the five-site result](../short/). Two complete implementations agreed. A fresh-context Codex review also tested the difference relations modulo 103, all 276 weight-five matches, the parameters of all 368 recorded matches, and sample signed arrays. It flagged the order convention clarified above. This was an internal review.

## Formal scope

Use Lean 4.19.0 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). From this directory, set `MATHLIB` to a built checkout, then run

~~~sh
SRC="$PWD"
cd "$MATHLIB"
DEPS="$(lake env printenv LEAN_PATH | python3 -c 'from pathlib import Path; import sys; print(":".join(str(Path(p).resolve()) for p in input().split(":") if p))')"
export LEAN_PATH="$SRC:$SRC/../division:$SRC/../skew:$DEPS"
cd "$SRC/../division"
lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o LaurentDiv.olean LaurentDiv.lean || exit 1
cd "$SRC/../skew"
lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o LaurentEnds.olean LaurentEnds.lean || exit 1
cd "$SRC"
for f in OneSite Box
do
  lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
done
~~~

[OneSite.lean](OneSite.lean) proves the normalized one-variable theorem from ternary coefficients, the exact Laurent norm and equality of supports off zero with a single sign at zero. [Box.lean](Box.lean) proves the two projection inequalities and the step splitting a map preserving equal differences across a signed sum. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. The geometric induction, earlier classification and enumerations are mathematical and computational parts of the proof outside Lean.

## Manuscript and contributions

The self-contained amsart source contains its bibliography. Extract the archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error chains.tex` three times. The PDF was built from that source and all 17 pages were visually checked.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the proofs, computational tests, Lean formalization and manuscript. See the [source review](../status-2026-12-17.md).
