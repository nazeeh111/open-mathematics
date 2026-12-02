# Balanced cuts in Lean

`BalancedCuts.lean` models an arbitrary complex-valued eight-leg tensor with
six symbols per leg. A permutation orders the legs for a four-versus-four
flattening. The rows and columns are indexed by four symbols, giving a
matrix of size 1296 by 1296.

- `rowGram_opposite` proves that an identity row Gram matrix for one ordered
  cut implies the identity row Gram matrix for its complementary cut.
- `normSq_sum` proves that a single identity row Gram equation forces the
  squared norm of the scaled tensor to equal 1296.
- `normalize_normSq_sum` and `normalize_rowGram` prove that dividing the tensor
  by 36 produces a unit vector whose reduced matrix on that cut equals
  the identity divided by 1296. The same applies to the complementary cut.

These conclusions are conditional on a cut equation. Existence of a tensor
satisfying all cuts simultaneously remains open in this formalization.

With Lean 4.19.0 and Lake, run these commands from this directory.

```sh
lake update
lake exe cache get
lake build
```

The file prints the theorem dependencies for an axiom check. Each audited balanced-cut theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Candidate checks

`CandidateChecks.lean` uses Laplace expansion of integer minors followed by
reduction modulo 2 or 3. Its edge order, weights, and representative cuts
match [candidate.py](../candidate.py), which instead uses modular elimination.
The check yields 28 cuts of rank pair `(4, 4)`, four of `(3, 4)`, and three
of `(2, 2)`, with the seven deficient cut labels fixed by a second theorem.

The largest order of a nonzero minor equals the rank over a field. This
standard bridge and the Fourier and controlled-phase arguments in
[candidate.md](../candidate.md) give the interpretation of the finite
arithmetic check. Lean also verifies that any assignment of unit-modulus
phases to the eight pairs of binary and ternary symbols gives a unit vector
when the amplitudes have scale `1/1296`. The phases of the candidate have
unit modulus because their exponents are purely imaginary.

The finite minor checks use kernel reduction and depend on `propext`. The normalization theorem uses
`propext`, `Classical.choice`, and `Quot.sound`.

## Split-sector purity bound

`SplitPurity.lean` verifies the affine certificate for the 33 active rows
exported from [split_purity.py](../split_purity.py). The rational arithmetic
checks prove nonnegativity of the weights, cancellation of the 49 other
coordinates, a coefficient of `-1` at the target coordinate, and a constant
of `3/16`. The real-valued theorem `sectorBound` takes the 33 row inequalities
as hypotheses and concludes that the coordinate for sector purity is at most
`3/16`. The derivation of those inequalities from a six-level AME tensor is
given separately in the mathematical write-up.

## Bell phase tangent check

`BellTangent.lean` rebuilds the balanced cuts, displacement bases and
character matrices from the binary and ternary Bell phase weights. Among
the 28 cuts where both frequency maps are invertible, a nonzero binary
mode fails on at least 12 cuts and a nonzero ternary mode fails on at
least six. Each minimum is attained. The two exact counts agree with
[the Python frequency audit](../bell_tangent.py).

The theorem `productCutBound` gives the corresponding cardinality result
for intersecting the survival sets. If one factor fails on at least six
of the 28 cuts, the product preserves at most 22. The interpretation of
the modular frequency tests as Fourier-linearized phase equations is
the mathematical bridge. The finite checks use `native_decide` and depend
on `Lean.ofReduceBool` and `propext`. The cardinality theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`.
