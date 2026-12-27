> Historical verification scope. This note describes the [earlier proof](https://github.com/nazeeh111/open-mathematics/tree/62330fde94969b2b1e95459d97682b2e781e614c/problems/19-integer-lattice-tiles). See the [current guide](README.md) for the new result.

# Lean checks for integer-lattice tiles

Use Lean and mathlib 4.19.0. From this directory, run `lake build`. With
the pinned mathlib imports already built or unpacked, `./check.sh` checks the
modules directly with Lean in a fresh temporary output directory. Its final
module restates the main interfaces and prints their transitive axioms. This
interpreted mathlib cache command works even if its native cache executable
is unavailable.

```sh
lake update
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Analysis.Convex.Function \
  Mathlib.Analysis.SpecialFunctions.Log.Basic \
  Mathlib.MeasureTheory.Function.Floor \
  Mathlib.MeasureTheory.Function.SpecialFunctions.Basic \
  Mathlib.MeasureTheory.Integral.Pi \
  Mathlib.MeasureTheory.Group.FundamentalDomain \
  Mathlib.MeasureTheory.Measure.Haar.OfBasis \
  Mathlib.MeasureTheory.Measure.Hausdorff
lake build
```

- `Target.lean` expresses the geometric question using Euclidean space,
  Lebesgue volume and Hausdorff surface measure.
- `CenteredLattice.lean` proves that coordinate rounding minimizes squared
  Euclidean distance to the standard integer lattice. It also proves the
  sharp squared covering bound and the resulting necessary radius for any
  integer translational cover.
- `GaussianMass.lean` constructs the centered cube as a fundamental domain
  and proves that integrating the unnormalized isotropic Gaussian kernel over
  it gives at least the translated Gaussian integral over any measurable
  finite-measure fundamental domain for the same translations.
- `GaussianFactorization.lean` applies Fubini to bound the mass on the
  fundamental domain by the product of the one-dimensional masses.
- `EntropyGap.lean` proves the logarithmic bound, the concavity chord estimate,
  and the strict square-root factor under their scalar hypotheses.
- `BallLimit.lean` proves the small-noise limit of the scalar perimeter bound
  and the resulting strict gap when the bound holds at all sufficiently small
  positive noise levels.

The paper supplies the entropy and Fisher-information estimates and the
perimeter comparison.
