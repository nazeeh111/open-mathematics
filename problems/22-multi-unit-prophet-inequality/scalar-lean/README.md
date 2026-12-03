# Derivative of the two-step scalar update

[Balance.lean](Balance.lean) checks the local calculus in the [single-unit proof](../single-unit.md). It computes the derivative along a transfer of mesh length from the second step to the first and proves that the derivative is positive when the first length is positive, the lengths are ordered, and the intermediate value is positive.

The sign proof uses a quantitative lower bound. Let `z` be the input raised to the first step's exponent, `w = (1−h)z`, `y = w−ha`, and `u = 1−s`. The inequality `log(y/w) ≤ y/w−1` bounds the effect of lowering `w` to `y`. The inequality `1+t ≤ exp(t)` bounds the negative-power term. Together with the zero-parameter bound these give `uD ≥ a((h−s)log y + hs)` for the normalized derivative `D`.

The finite transfer comparison, convergence of the averaging sweeps, and the identification of the recurrence with the prophet ratio are proved or cited in the single-unit note.

With Lean 4.19.0 and Mathlib v4.19.0, run `lake update`, `lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.SpecialFunctions.Log.Deriv`, and `lake build` in this directory. The source prints the Lean axiom dependencies of the main results.
