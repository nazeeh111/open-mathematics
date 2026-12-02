# Counting strict decreases

[Counting.lean](Counting.lean) checks the finite counting step used in [the growing-rejection comparison](../growing-rejections.md). It defines the count by a sum of strict-step indicators, proves the signed telescope, and bounds each summand by the per-step cap times its indicator. Increasing or flat steps contribute a nonpositive signed drop. Any lower bound on the endpoint drop therefore bounds the cap times the count from below.

Apply the theorem to the sequence of adjacent prophet ratios, or to the negatives of the Poisson additive constants to count strict increases there. The uniform regret estimates and the individual step caps are inputs proved in the written argument.

Use Lean 4.19.0 and the pinned Mathlib v4.19.0 revision.

```sh
lake update
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Real.Basic Mathlib.Tactic.Ring
lake build
```
