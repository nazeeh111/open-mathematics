# Hinge quadrature error

[Hinge.lean](Hinge.lean) checks the maximal difference between the value of a hinge at a mean and its chord through the endpoints of the interval. If the mean is the convex combination of the two endpoints with right weight w, the upper bound is the interval length times w times one minus w.

The Lean check covers the individual hinge inequality. The written quadrature argument handles the hinge mixture, beta density, and interval partition.

Use Lean 4.19.0 with the pinned Mathlib revision.

```sh
lake update
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith
lake build
```
