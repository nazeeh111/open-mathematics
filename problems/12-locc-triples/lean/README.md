# Lean certificate

Run from this directory with Lean 4.19.0. The files use only its bundled
standard library. The `lean-toolchain` file selects that version for Elan users.

```sh
build_dir="$(mktemp -d)"
lean -o "$build_dir/HermitianCoordinates.olean" HermitianCoordinates.lean
lean -o "$build_dir/Clifford.olean" Clifford.lean
lean -o "$build_dir/FlagExample.olean" FlagExample.lean
lean -o "$build_dir/BlockDilation.olean" BlockDilation.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/FeedbackCenter.olean" FeedbackCenter.lean
LEAN_PATH="$build_dir" lean Acceptance.lean
```

`Clifford.lean` proves the coefficient identities for the five Pauli tensor
generators over Gaussian integers. It checks Hermitian symmetry, unit squares,
pairwise anticommutation, the trace pairing, and Hermitian symmetry of
the distinct imaginary products. The finite computations use the kernel to
check the proofs.

`HermitianCoordinates.lean` establishes inverse coordinate maps for Hermitian
arrays over a scalar type with involutive negation and fixed zero. The square
array uses one scalar per ordered pair. The arithmetic lemmas identify the
first ranks with more than three and seven scalar coordinates.

`FlagExample.lean` checks the weight normalization, the scaled Gram product
for the coefficient vector of `v = n₁ + n₂`, and the resulting weighted
reconstruction after clearing denominators. It also checks the strict
rational perturbation gap `3/25 < 1/4`.

`BlockDilation.lean` proves the symbolic block identity used to replace
two cross-product Hermiticity conditions with commutativity of Hermitian
dilations. Its hypotheses state the zero and adjoint laws for the block
entries. The acceptance module also checks integer matrix examples.

`FeedbackCenter.lean` checks the feedback center's two complementary effects
using scaled Gaussian-integer matrices. It verifies Hermiticity, the zero
orthogonality traces, the tag-sign conjugation and commutation identities,
and the positive leading Schur minors. The rank-one Bob POVM at this center
is certified separately by the rational root verifier.

The geometric dimension count and LOCC arguments are in the mathematical
writeups.
