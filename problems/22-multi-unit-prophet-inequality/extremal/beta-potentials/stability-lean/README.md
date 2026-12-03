# Stability tradeoff powers

[Tradeoff.lean](Tradeoff.lean) checks the elementary gain bounds when the long-horizon weight is u to the kth power. The upper bound splits at a constant multiple of u. The lower bound tests a step proportional to u with a sufficiently small coefficient. Both bounds use the power k+1 of u.

These theorems address the scalar tradeoff. The reduction from prophet ratios to this tradeoff and the beta-potential stability estimates are part of the written argument.

With Lean 4.19.0 and the pinned Mathlib revision:

```sh
lake update
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
```

[Leading.lean](Leading.lean) proves the polynomial recurrence for the
difference from the candidate maximum. For nonnegative trial steps and a
positive center, the difference is nonnegative and vanishes only at the
center when the exponent parameter is positive. This gives the exact
scalar maximum and its unique maximizer under the prescribed slope
relation.
