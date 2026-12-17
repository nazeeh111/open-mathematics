# Lean 4 verification of nowhere-zero vectors

[Generic.lean](Generic.lean) proves the [new preprint’s](../generic.pdf) affine matrix theorem in every dimension over every finite field of order at least four **except five and seven**. The hypotheses concern just the field, the index type and invertibility. Both forbidden vectors are arbitrary. The zero special case is the original matrix problem on this range.

## The statements to check

| Theorem | Conclusion |
|---|---|
| `AJT.prime_ge_eleven` | Affine avoidance over the prime field at every prime at least eleven |
| `AJT.affine_except_five_seven` | Affine avoidance for the stated finite fields and arbitrary finite index types |
| `AJT.nowhere_zero_except_five_seven` | Input and output both have full support |
| `AJT.Audit.affine` and `AJT.Audit.original` | Both conclusions for `Fin n`, spelling out the row sums |
| `AJT.Audit.at_prime` | The affine prime-field conclusion with explicit row sums |

The [direct callers](Audit.lean) use `IsUnit A` for invertibility in the square matrix ring. They include dimension zero. The axiom reports for the final results list only `propext`, `Classical.choice` and `Quot.sound`. There is no problem-specific axiom, admitted lemma, native decision oracle or assumed numerical certificate.

## How the proof works

1. [Weights.lean](Weights.lean) proves the translation and rank argument from first principles using real functions. A frame supplies a mean-zero test function with value one at zero, field labels, a spanning family of vectors and its dual. At each nonzero frequency another family spanning the **same spaces at each letter** admits strictly positive weights giving cancellation at every translate. Repeated letters are allowed. The proofs of `shift` and `all_detect` use private points of an irredundant cover. The proof of `count` constructs an injective real linear map. For a frame with S slots and dimension D, an independent sublist of length r and a dual system give |K|ʳ Dᵐ ≤ Sᵐ. Applying this to both lists rules out coverage when S² < |K|D². The lemma `matrix` extracts the vector.
2. [Sampling](Generic/Sampling.lean) and [PathFrame](Generic/PathFrame.lean) realize the interpolation construction in Section 7 of the paper. Local solutions for different frequencies may lie in disjoint intervals. Sampling the polynomial path preserves the span at each letter. [Section](Generic/Section.lean) continues a kernel vector through a full-row-rank system by polynomial elimination. [LocalPaths](Generic/LocalPaths.lean) preserves strict inequalities nearby. [Right](Generic/Right.lean) and [Boxes](Generic/Boxes.lean) turn finite residual and enclosure bounds into exact solvability and positivity over the reals.
3. The constructions [at 11](Generic/At11.lean), [at 13](Generic/At13.lean) and [at 17](Generic/At17.lean) use respectively five signed pairs and a three-dimensional block, seven lines in the plane, and eight lines in the plane. A strictly diagonally dominant matrix at zero is handled by [Cholesky elimination](Generic/Cholesky.lean). The path degree allowances are 5, 6 and 8. With sampling length 1024 the frame sizes are as follows.

   | Prime | S | D |
   |---|---|---|
   | 11 | 13 × 1029 | 4096 |
   | 13 | 7 × 1030 | 2048 |
   | 17 | 8 × 1032 | 2048 |

   These use the dimensions and alphabets of Section 4, with explicit local solutions verified by Lean. The optimal construction in Section 3 has a separate proof by interpolation at squared tangents.
4. [MatrixWeights.lean](MatrixWeights.lean) supplies all remaining primes in range. For 19, 23, 29 and 31 it uses the [earlier paper](../matrix-weights.pdf). The [real recurrence](MatrixWeights/Wave.lean), [trace bounds](MatrixWeights/TraceBounds.lean), [cyclic multiplication](MatrixWeights/CyclicWeights.lean) and [block construction](MatrixWeights/BlockFrame.lean) give exact positive cancellations. The [scalar proof](MatrixWeights/Scalar.lean) and [alphabets](MatrixWeights/Alphabets.lean) implement the Peng–Wu construction at primes at least 37.
5. [Extension](MatrixWeights/Extension.lean) proves the required coefficient exists when the characteristic is strictly smaller than the field order. Substitution by the inverse matrix and the Frobenius identity detect that coefficient. [Transfer](MatrixWeights/Transfer.lean) handles arbitrary finite fields, including prime-order fields presented in a different way.

The count above keeps all m labels. The sharper exponent m − 2, the two extra forbidden hyperplanes and the precise finite abelian group bound in the paper have separate written proofs. This verification does not settle arbitrary matrices over the two exceptional fields.

## Replay

Use Lean 4.19.0 and [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), pinned in this directory. With Python 3.11 or later, run the two data comparisons here. They check the generated modules byte for byte. The second script needs the sibling [matrix-weights directory](../matrix-weights/) with its JSON tables and cyclic-ring code. The Lean proofs treat every number as untrusted input.

~~~sh
python3 -I -B generate_generic.py
python3 -I -B regenerate.py
python3 -I -B independent.py
python3 -I -B replay.py --plan
~~~

The [independent arithmetic check](independent.py) reads the Lean data files directly. The [verification record](../verification.md) lists the tested equations and inequalities.

For a fresh dependency checkout using Lake, the following commands install the dependencies, build the libraries and print the axiom reports in the callers. The cache step is optional.

~~~sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Generic.lean
lake env lean -DwarningAsError=true Audit.lean
~~~

For a separate rebuild of the 43 project modules, `lake env python3 -I -B replay.py` places the new objects first on the search path and checks the import graph from [Audit.lean](Audit.lean). The initial replay used local names for the new modules before adding the Generic namespace to their imports. The repository includes the direct callers of the resulting theorems. This replay used local compiled dependencies at the pinned revision and direct calls to `lean -j1 -DwarningAsError=true -o <output> <source>` with a separate output tree on `LEAN_PATH`. The large integer certificates can take time to reduce.

## Earlier coefficient implications

[Certificate.lean](Certificate.lean) uses Mathlib’s combinatorial Nullstellensatz. The theorem `AJT.Coefficient.affine_of_coeff` proves the implication for positive powers of every input and row form over any field. Given a nonzero top coefficient whose exponents fit the grid, it checks the degree and invariance under shifts and extracts the two nonvanishing conditions. Theorem `nowhere_zero_of_coeff` specializes this to the whole finite field and forbidden value zero. Theorem `affine_of_doubled` starts with the row coefficient and equal cardinalities in equation (1.1) of the [cyclic flats paper](../cyclic.pdf).

These three implications assume a coefficient. General existence of the doubled coefficient remains open. The affine and ordinary theorems in [Generic.lean](Generic.lean) discharge their own hypotheses without assuming such a result. The [verification record](../verification.md) describes the distinct scope of the bounded-dimension checks.
