# Lean proofs for the Alon–Jaeger–Tarsi problem

## Positive weights and the original matrix conclusion

[Weights.lean](Weights.lean) is an all-dimensional implication for the [matrix-weight paper](../matrix-weights.pdf). A `Frame K A D` specifies a mean-zero test function on the finite field K with value 1 at zero, a letter in K for each index in A, real vectors with coordinates in D, a dual family giving the identity, and positive weights giving exact cancellation for every nonzero frequency and translation. Letters may repeat.

In the namespace `AJT.Weights.Frame`, `shift` transfers a nonzero evaluation along one normal using a point private to its hyperplane. The lemma `all_detect` gives detection at every combination of the normals. The theorem `count` uses an injective real linear map to prove |K|ʳ |D|ᵐ ≤ |A|ᵐ for any independent sublist with r elements and a dual system. This version retains all m labels. Theorems `two_lists` and `avoid` exclude a cover by two independent lists when |A|² < |K| |D|². Theorems `matrix` and `nowhere_zero` apply this to an arbitrary invertible matrix over K, with arbitrary prescribed forbidden values and with zero forbidden respectively.

The frame and the cardinality bound are explicit hypotheses of these implications. The file proves neither the existence of the numerical data for a particular prime nor the sharper two-deletion bound. Section 4 and the [separate exact checks](../verification.md) address the finite constructions. No avoidance theorem is assumed. The five axiom reports in this file use only `propext`, `Classical.choice` and `Quot.sound`.

## A coefficient certificate gives a matrix witness

[Certificate.lean](Certificate.lean) uses Lean 4.19.0 and [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). All statements are in the namespace `AJT.Coefficient`.

* `affine_of_coeff` proves the implication for positive powers of every input and row form over any field. Given a nonzero top coefficient whose exponents fit the grid, it constructs the existence assertion for arbitrary prescribed input and output exclusions. The proof checks the total degree and the invariance of this coefficient under shifts, applies Mathlib's combinatorial Nullstellensatz, and extracts the two nonvanishing conditions.
* `nowhere_zero_of_coeff` specializes to the whole finite field and forbidden value zero. Its conclusion is the original pair of conditions on a vector and its matrix product.
* `affine_of_doubled` starts with the row coefficient and the equal cardinalities of the two index sets in equation (1.1) of the [cyclic flats paper](../cyclic.pdf). It proves the implication for all finite fields with at least four elements. This direction does not require the complementary determinant condition or invertibility.

The coefficient is a hypothesis of each implication. There is no assertion here that every invertible matrix admits such a certificate. The geometry producing certificates for special classes, and the reductions over the five-element field, are outside this file. See [verification and credits](../verification.md) for the separate arithmetic checks.

In this directory, with the pinned Lean toolchain available, the Lake configuration specifies the dependency for a fresh checkout.

~~~sh
lake update
lake exe cache get Mathlib/Combinatorics/Nullstellensatz.lean Mathlib/Data/Matrix/Mul.lean
lake build
lake env lean -DwarningAsError=true Certificate.lean
lake env lean -DwarningAsError=true Weights.lean
~~~

The cache step is optional. The recorded replay used the same Mathlib revision from local sources and invoked `lean -j1 -DwarningAsError=true -o Certificate.olean Certificate.lean` with the compiled dependencies on `LEAN_PATH`. The local replay for Weights.lean used the same command with the module name changed. The three coefficient axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.
