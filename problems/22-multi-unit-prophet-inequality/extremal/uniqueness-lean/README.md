# Finite Bellman contraction and fixed-point uniqueness

[Contraction.lean](Contraction.lean) checks the contraction used in the [uniqueness proof](../uniqueness.md). It couples two finite body distributions by their bin labels, with a shared zero atom of mass \(z\). The nonnegative bin weights sum to \(1-z\). The common escaped bonus is an arbitrary real \(c\ge0\).

The Lean theorems establish the following facts.

- The clamp is 1-Lipschitz in the maximum of the three input distances.
- The clamp recurrence equals the marginal differences of the finite call-function Bellman recurrence. The finite update preserves nonnegative slot marginals ordered by capacity. Its shared-tail behavior gives the one-step error bound \(ze+(1-z)L\), where \(e\le L\) is the prior marginal error and \(L\) bounds every bin-height difference.
- Starting at zero gives the geometric bound \((1-z^t)L\). Selecting a marginal at a time at most \(T\) for each bin gives a contraction factor \(1-z^T\).
- For \(z>0\), two fixed height vectors coincide. The proof takes an attained finite maximum of the coordinate distances and uses the strict contraction.

The file formalizes this part of the argument for real-valued finite arrays. The identification of the contact bins, the fact that every extremal law gives a fixed point, and the weak-limit and escaped-mean arguments are in the written proof. The formal fixed-point theorem is an at-most-one statement.

Use Lean 4.19.0 and the pinned Mathlib revision. To replay in this directory, run

    lake update
    lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
    lake build

With the pinned Mathlib already built, set the compiled package directories on LEAN_PATH and run lean Contraction.lean. The file prints the axiom dependencies of the main theorems.
