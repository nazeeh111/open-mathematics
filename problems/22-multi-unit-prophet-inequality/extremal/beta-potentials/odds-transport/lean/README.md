# Odds-transport Taylor coefficients

[Coefficients.lean](Coefficients.lean) checks the integer convolution in the [uniqueness proof](../README.md). It rewrites each product of two binomial coefficients using nested subset counting, sums the resulting hockey-stick identity, and checks the cross-multiplied coefficient ratio at adjacent horizons.

The differentiation, power-series expansion, and moment uniqueness are in the written proof.

With Lean 4.19.0 and the pinned Mathlib revision, run:

```sh
lake update
lake exe cache get Mathlib.Data.Nat.Choose.Sum
lake build
```
