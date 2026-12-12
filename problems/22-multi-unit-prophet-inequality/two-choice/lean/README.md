# Lean 4 verification of components

This project pins Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In this directory run

```sh
lake update
lake exe cache get
lake build
```

Each source prints axiom dependencies for its principal declarations. The proofs use no placeholders and declare no additional axioms.

| File | Scope |
| --- | --- |
| [Interpolation.lean](Interpolation.lean) | Constructs the finite call function, Bellman values and supporting slopes for arbitrary capacity. Proves an adjacent interpolation bound using long-policy slopes. |
| [Discrete.lean](Discrete.lean) | Builds visits recursively for supplied two-row arrays. Proves the signed algebraic identity and summation formulas. |
| [Excess.lean](Excess.lean) | Proves pointwise logarithmic and odds estimates under the scalar bounds in the paper. |
| [Rounding.lean](Rounding.lean) | Proves the split product identity, its floor bounds and error bounds for multiplication trees on the unit interval. |
| [Margin.lean](Margin.lean) | Checks scalar implications of the analytic bounds, including the final margin. |

These theorems concern the indicated data and inequalities. The compact extremizer argument, identification of optimal visits, estimates linking all stages, generation and validation of all numerical inputs, correspondence to the C++ implementation and conclusion about the infimum have no end-to-end Lean proof here.
