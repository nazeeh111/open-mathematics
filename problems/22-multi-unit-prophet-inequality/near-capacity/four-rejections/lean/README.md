# Fourth-diagonal transfer arithmetic

[Transfer.lean](Transfer.lean) verifies the complementary count identity for any selection and rejection capacities, the corresponding coverage slack identity, and the ratio comparison from separated additive gaps. It derives the monotonicity of the normalized cap quotient from the concavity chord at the origin. It also checks the interval slack propagation and the width-squared-over-eight allowance from the convexity chord for the benchmark plus a quadratic.

The probability laws, benchmark curvature, and discrete policy calculations are supplied by the written proof and exact replay. The Lean statements cover the finite transfer arithmetic given those bounds.

Use Lean 4.19.0 and the pinned Mathlib revision.

```sh
lake update
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
```
