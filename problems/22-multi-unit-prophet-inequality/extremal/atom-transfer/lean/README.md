# Atom-transfer gain and binomial loss

[Gain.lean](Gain.lean) verifies two parts of the atom-transfer argument. First, the call-response recurrence gives an explicit lower bound on the change in slack. Second, a binomial coefficient moment bounds the expected overflow above the selection cap. The proof bounds the excess at each integer count by the number of its subsets of size one more than the cap, then computes that expected subset count by the binomial theorem.

The file checks the algebraic consequences of the call-response inequalities. The construction of the atom change and its Bellman interpretation are in the written argument.

Replay using Lean 4.19.0 and the pinned Mathlib v4.19.0 revision.

```sh
lake update
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Nat.Choose.Sum Mathlib.Data.Real.Basic Mathlib.Tactic.Ring
lake build
```
