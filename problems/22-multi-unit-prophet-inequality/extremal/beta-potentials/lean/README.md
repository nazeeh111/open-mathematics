# Beta-potential certificate algebra

[Certificate.lean](Certificate.lean) checks the supporting-row and linear-program arguments used by [the exact verifier](../verify.py). It proves the finite weighted supporting bound, equality at an active reference, and the upper bound from nonnegative constraint multipliers and residual coordinate boxes. The fixed root is represented directly by the constant terms in the objective and constraint rows.

The continuous beta-region integration, the construction of active intervals, and the Python implementation are covered by the written derivation and exact replay. The Lean theorems concern the finite algebra.

Run with Lean 4.19.0 and the pinned Mathlib v4.19.0 revision.

```sh
lake update
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Real.Basic Mathlib.Tactic.Ring
lake build
```
