# Pivots, parity checks and nowhere-zero vectors over the five-element field

Nazeeh Abdul-Hadi

The manuscript proves affine avoidance for invertible matrices through
order 23 over the field of five elements. The extra-form result is
homogeneous and holds through rank 18. The only pdfLaTeX input is
`pivots.tex`. Use three passes. All earlier results are cited by revision.

## Integer replay

Run the following commands here or in `anc` in the source archive.
They require Python 3.11 or later and a C++17 compiler.

~~~sh
python3 -IB cases.py
python3 -IB verify7.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror four.cpp -o four
./four
c++ -std=c++17 -O3 -Wall -Wextra -Werror ten.cpp -o ten
./ten
python3 -IB matrix.py
~~~

* `cases.py` checks 11,251 partitions at rank 18, then 45,015 at order
  23, and all 32,768 graphs on six vertices. It expects five and 310
  weight profiles and 100 graphs.
* `verify7.py` computes both integer character transforms from the
  definitions, checks the signs and support bounds used by the stored
  multipliers, and checks positivity for all admissible source types.
  The numbers in `five.json` and `six.json` are data. Their names give the
  numbers of unit positions. The exact positive numerators are
  29012140832202058998848 and 121179155305018722712276. Dividing by
  4 times 5 to the seventh power times the scale of 10 to the fifteenth
  gives lower bounds of 93 and 388 after rounding up. No optimizer is
  needed to check the inequalities. The geometric reasons for the
  constraints are proved in the paper.
* `four.cpp` counts 175,976 configurations. In 47,980 the first
  coefficient vanishes. Of the admissible ninth points 732 fail all
  further tests, at most one per configuration.
* `ten.cpp` adapts the projective search in the earlier paper on
  collisions. It prints the number of calls for each number of selected
  points from one through ten. Compare columns four through six with
  the table in the paper. None of the six searches reaches eight.
* `matrix.py` tests the rank-one transfer by direct multiplication on
  12,000 translated problems in dimension two and 16 deterministic
  examples of dimension 23. It also checks the original quantifiers on
  the larger examples and detects a failure over the field of three
  elements. These examples are separate from the proof.

## Lean checks

With Lean 4.19.0 and Std, run

~~~sh
lean -j1 -DwarningAsError=true Profiles.lean
~~~

This checks the compressed parameter and support arithmetic and the
last numerical deductions from the two residual bounds. The computation
of the residuals and the geometric interpretation are outside Lean.

The separate transfer files use Lean 4.19.0 and the mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. With the compiled mathlib
and its dependencies already on LEAN_PATH, run

~~~sh
export LEAN_PATH=".:${LEAN_PATH}"
lean -j1 -DwarningAsError=true -o Transfer.olean Transfer.lean
lean -j1 -DwarningAsError=true Acceptance.lean
~~~

These prove the equivalence of the two matrix assertions for a fixed
order, including an explicit statement over ZMod 5. The proof uses the
rank-one argument of the SII MathRSI team. It does not presuppose a
proof of either assertion. It does not prove the bounded matrix
theorem itself. The independent-face argument, the finite geometry,
and the deduction of homogeneous avoidance over the field of five
elements remain written proofs.
