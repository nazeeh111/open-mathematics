# Convex interval certificates in Lean

[Interval.lean](Interval.lean) verifies the sufficient interval test used in the [quantile oracle](../README.md). For a convex function \(f\) on \([l,h]\) with derivative \(d\) at \(w\in[l,h]\), its tangent \(f(w)+d(x-w)\) lies below \(f(x)\) throughout the interval. The Lean proof uses both secant inequalities, so the base point can be an endpoint. If the tangent is nonnegative at both endpoints, it certifies nonnegativity of the gap on the whole interval. In particular it suffices that \(f(w)\), \(d(l-w)\), and \(d(h-w)\) are all nonnegative.

The file also verifies the finite summation step of the cutoff-rounding bound. Given the conditional coupling bounds from the written proof, the accumulated layer loss is at most \(n(n-1)hq/2\). The probabilistic coupling, the converse minimizer certificate, and the exact rational implementation remain in the written proof and Python replay.

Replay with Lean 4.19.0 and the pinned Mathlib revision.

    lake update
    lake exe cache get Mathlib.Analysis.Convex.Deriv Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
    lake build

The source prints the axiom dependencies of the verified statements.
