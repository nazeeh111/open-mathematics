# Lean verification

The [mathlib project](mathlib/) contains the universal ququart discrimination proof, its [operational statement](mathlib/AcceptanceDirect.lean) and a [clean build and kernel replay](mathlib/verify_direct.py).

## Earlier standard-library certificates

Run from this directory with Lean 4.19.0. The files use only its bundled
standard library. The `lean-toolchain` file selects that version for Elan users.

```sh
build_dir="$(mktemp -d)"
lean -o "$build_dir/HermitianCoordinates.olean" HermitianCoordinates.lean
lean -o "$build_dir/Clifford.olean" Clifford.lean
lean -o "$build_dir/FlagExample.olean" FlagExample.lean
lean -o "$build_dir/BlockDilation.olean" BlockDilation.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/FeedbackCenter.olean" FeedbackCenter.lean
lean -o "$build_dir/CommonLine.olean" CommonLine.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/HollowExtension.olean" HollowExtension.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/ProjectiveBranches.olean" ProjectiveBranches.lean
lean -o "$build_dir/QubitContinuation.olean" QubitContinuation.lean
lean -o "$build_dir/DetectorWeights.olean" DetectorWeights.lean
lean -o "$build_dir/SpinDetector.olean" SpinDetector.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/MatchingExtension.olean" MatchingExtension.lean
lean -o "$build_dir/SpinGram.olean" SpinGram.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/BellTagWeights.olean" BellTagWeights.lean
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

`CommonLine.lean` checks the singleton-column step for nonempty three-by-three
Boolean supports with no pair of distinct rows or columns overlapping in
exactly one position. It derives the latter property from a zero inner
product under explicit scalar multiplication and conjugation laws. It also
checks the integer difference-of-squares identity used for the endpoints.

`HollowExtension.lean` derives the qutrit cross-product relation from the
cofactor equality. It proves that matching either first-row/column pair
by a diagonal phase gives a symmetric matrix when that pivot admits
multiplicative cancellation. It also checks the quaternion signs and
compressed cross forms, including the symbolic changes under the diagonal
phase factors over Gaussian integers.

`ProjectiveBranches.lean` derives anticommutation of the centered sign
operator from conjugation of a projector to its complement. It proves the
converse under cancellation of doubling and that the sign squares to one
for complementary orthogonal idempotents. Exact Pauli examples check a
swap and anticommutation and distinguish commuting from anticommuting.

`QubitContinuation.lean` verifies the linear overlap argument behind
replacing a nonscalar qubit effect by its two spectral projections.
It assumes the two-eigenvalue effect decomposition and cancellation
by the nonzero spectral gap. It also proves preservation for every
weighted combination of the two projections once both preserve the
overlap.

`DetectorWeights.lean` proves the capped-weight inequality used in the
fractional Schmidt partial-sum bound. With a threshold separating the
upper and lower eigenvalues, it bounds the weighted sum by the scaled
upper sum plus the remainder times the threshold. The proof works on
integer-scaled data, covering rational data after denominator clearing.
The spectral reduction producing these weights is in the writeup.

`SpinDetector.lean` verifies the strictly positive principal minors of
both rational two-by-two restricted margins from the quaternionic branch
fixture. It clears the common positive denominator and proves, by completing
the square, that both forms are positive on nonzero integer coordinates.
The same identity applies over the reals. The quaternionic restrictions
and construction of the two margin matrices are checked by the Python fixture.

`MatchingExtension.lean` proves that the two cell amplitudes vanish
under the two overlap equations when the cycle phases are neither equal
nor opposite. It checks the example with phase `(3+4i)/5` for all four
sign choices. It also verifies the exact positive Sylvester minors of
the imprimitive-graph fixture after subtraction of `(6/5) I`, and
positivity on nonzero integer coordinates with the common denominator
cleared. It checks the squared-norm parallelogram over Gaussian integers
and the finite cross-mass bound of two at total squared mass four, using
integer-scaled real amplitudes. The compression and graph reductions are
in the writeups.

`SpinGram.lean` checks the quaternionic Gram cubic at the rank-one
endpoint. Its three vanishing pair minors give `D = −2g₀g₁g₂`,
strictly negative for positive diagonals. It also verifies that the
imaginary Gram cycle `Re(a c conj(b))` is the negative determinant
of the three imaginary coordinate vectors. These are polynomial
identities on integer-scaled data. The rank and crossing arguments
are in the writeup.

The geometric dimension count and LOCC arguments are in the mathematical
writeups.

The [mathlib project](mathlib/) also preserves checks of the real Gram cubic
crossing, quaternionic Schur determinant identity and Moore Gram cubic.

`BellTagWeights.lean` checks which label weight vanishes for every pair
of nonzero Bloch components, and that all surviving labels force an axis.
The scalar checks are over integers, hence also over rational data by
homogeneity. It also checks the coordinate-plane invariance test for a
conjugate-Hodge-fixed skew form and that its antilinear square is the
negative squared norm times the identity, over Gaussian-integer entries.
