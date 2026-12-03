# Exact rational matrix multiplication

`ExactCoefficient.lean` proves that a scheme with the ordinary multiplication
tensor computes every output entry of a product of rational 4-by-4 matrices.
The theorem allows any finite number of terms and uses the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

`Baseline48.lean` checks all 4,096 coefficients of the 48-term baseline using
exact rational arithmetic with `native_decide` and applies the general theorem.
This concrete check additionally depends on `Lean.ofReduceBool`, which trusts
the native evaluation. The generated data encodes row-major arrays as ASCII
integers with an offset and a common denominator per component.

From this directory, regenerate and check with Lean 4.19.0 and the pinned
mathlib revision.

```sh
python3 generate_baseline.py
lake update
lake exe cache get
lake build
```
