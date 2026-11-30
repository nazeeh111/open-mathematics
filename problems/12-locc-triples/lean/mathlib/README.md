# Optional real Gram crossing certificate

`SpinCrossing.lean` uses Lean 4.19.0 and mathlib v4.19.0
(`c44e0c8ee63ca166450922a373c7409c5d26b00b`). With those versions,
run the following commands from a mathlib checkout. Set `certificate`
to the absolute path of `SpinCrossing.lean` in this directory.

```sh
lake build Mathlib.Topology.Order.IntermediateValue Mathlib.Topology.Algebra.Ring.Real Mathlib.Tactic.Ring
lake env lean "$certificate"
lake env lean "$(dirname "$certificate")/SpinSchur.lean"
```

The certificate proves that continuous real Gram data with a strictly
positive center cubic and nonnegative rank-one endpoint diagonals have a
zero on each side of the center. It proves the positive weights close
the affine pair entrywise and that scaling preserves each cubic zero.
The mathematical writeup constructs the quaternionic Gram path and
explains how its two roots produce a discrimination protocol. The Std
acceptance module does not depend on mathlib.

`SpinSchur.lean` expands the two-by-two quaternionic Schur determinant
for arbitrary real quaternionic entries and identifies it with the
Moore cubic multiplied by its pivot. It also proves that the Moore
cubic vanishes for three arbitrary two-component quaternionic columns
over the reals, by normalizing the resulting coordinate polynomial.

`TreeVariance.lean` proves the finite conditional variance identity in a
real inner-product space. It telescopes the identity on finite
martingale trees with arbitrary finite branching, including prefixes obtained by stopping at arbitrary
nodes. A uniform bound on stopped terminal energies then bounds the
expected sum of squared increments. The LOCC-to-martingale reduction
and the concrete overlap-to-Alice estimate are in the mathematical writeup.
The tree certificate propagates any such edgewise increment bound.

```sh
lake build Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Tactic.Ring
lake env lean "$(dirname "$certificate")/TreeVariance.lean"
```


`PencilScore.lean` proves the oriented pair cancellation and three-vector energy identity used in the [quartic continuation test](../../pencil-score.md). Run `lake env lean "$(dirname "$certificate")/PencilScore.lean"` from the same mathlib checkout.
