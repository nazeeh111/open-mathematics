# Finite variation of a capped sequence

[Variation.lean](Variation.lean) checks the deterministic finite variation argument. The positive variation is bounded by the sum of the nonnegative step caps. The absolute variation is exactly the endpoint drop plus twice the positive variation. The probabilistic bounds used to supply the step caps are separate.

Use Lean 4.19.0 with the pinned Mathlib revision.

```sh
lake update
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
```
