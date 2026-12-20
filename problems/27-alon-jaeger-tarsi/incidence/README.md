# Incidences of short equations and nowhere-zero vectors in dimension twenty-four

Nazeeh Abdul-Hadi

This paper proves affine avoidance over the field of five elements through order 24. It builds on the earlier one-extra-form theorem through rank 19. The final counting argument uses the supports of several equations at once. The two eight-check counts refer to the target chosen in the proof.

## Reproduction

The only manuscript input is `incidence.tex`. Run pdfLaTeX three times with shell escape disabled. Run the following commands in this directory or in `anc` in the source archive. Python 3.11 or later with the standard library suffices.

~~~sh
python3 -IB directions.py
python3 -IB matrix.py
python3 -IB check.py
~~~

* `directions.py` counts 3,911 profiles, including the actual number of directions and the unused degree budget. For the last projection, the 64 step choices on six directions yield 24 sums of size 22 and 40 of size 25.
* `matrix.py` tests the homogeneous and affine formulations on 16 deterministic invertible matrices in dimension 24. It multiplies the reported witnesses by the original matrices. It also checks all 480 invertible two-by-two matrices over the five-element field with 25 translated targets each and detects the ternary counterexample. These examples test the statement separately from the proof.
* `check.py` uses the supplied integer multipliers, checks their signs and reconstructs the transform entries by counting dot products modulo five. The JSON case tuple lists the number of units, additional four-element lists, remaining doubles, minimum row support, weight of each additional list, and number of checks. The proof of the geometric restrictions is in the paper. No optimizer is required.

| Certificate | Types | Allowed | Positive numerator | Solutions at least |
| --- | ---: | ---: | ---: | ---: |
| f0 | 340 | 308 | 41178547929305620 | 33 |
| f1 | 420 | 341 | 1825649085911620 | 2 |
| f2 | 255 | 197 | 28961804928113680 | 24 |
| f3 | 420 | 330 | 28546978201697680 | 23 |
| eight | 918 | 759 | 1451279980503962731592 | 93 |
| seven | 1120 | 1003 | 5381024976157452436632 | 345 |

## Lean 4.19.0 with Std

~~~sh
python3 -IB emit.py | cmp - Inputs.lean
export LEAN_PATH=.
# From the repository use the earlier TraceShell source in ../lean
trace=TraceShell.lean
if [ ! -f "$trace" ]; then trace=../lean/TraceShell.lean; fi
lean -j1 -DwarningAsError=true --root="$(dirname "$trace")" -o TraceShell.olean "$trace"
lean -j1 -DwarningAsError=true TraceBound.lean
lean -j1 -DwarningAsError=true -o Types.olean Types.lean
lean -j1 -DwarningAsError=true -o Inputs.olean Inputs.lean
lean -j1 -DwarningAsError=true -o Transform.olean Transform.lean
lean -j1 -DwarningAsError=true Verify.lean
~~~

The emitter imports the case parameters, scale and multiplier data. The Lean calculation uses the real quadratic character formulas and integer digit extraction described in the paper. It checks the source restrictions and multiplier conditions numerically, computes the residual bounds and proves the six equalities and final inequalities by kernel reduction. The mathematical identification of the algorithm with the character sum, the projection argument, geometry and deduction of the matrix theorem are written proofs. The fixed-order equivalence of homogeneous and affine avoidance has its own proof in the preceding paper on pivots.

`TraceBound.lean` also checks the general trace orthogonality argument and the positive-margin implication on arbitrary finite lists. For the application take the discrepancy `Hy-uz` as syndrome. This file uses the existing `lean/TraceShell.lean`, included in the archive. The connection from each geometrically chosen system to the inputs of these general lemmas is outside the formal proof.
