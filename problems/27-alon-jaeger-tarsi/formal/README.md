# Lean 4 verification of nowhere-zero vectors

[Sharp/Field.lean](Sharp/Field.lean) proves the affine and original matrix assertions in every dimension over every finite field of order at least four **other than five**. It spells out each row sum. The input and output exceptions can be arbitrary. Taking zero exceptions gives the statement of the original problem. The proof permits a finite index type of any size, including zero.

## The statements to check

Every cover estimate below requires **irredundancy**. The members cover the space and each has a point in no other member. The hyperplane bounds use the essential quotient, where the only point annihilated by all the normals is zero. For the coset bounds the group is finite abelian and the common index is the index of the intersection of the underlying subgroups.

| Theorem | Conclusion |
|---|---|
| `AJT.nowhere_zero_except_five` | Both vectors have full support for every eligible field other than five |
| `AJT.affine_except_five` | Input and output exclusions are arbitrary on the same range |
| `AJT.prime_ge_seven` | Affine avoidance at every prime at least seven |
| `AJT.Seven.two_extra` | Affine avoidance with at most two additional proper affine hyperplanes at these primes |
| `AJT.Weights.Path.Sector.bound` | At p = 2h+1 ≥ 5 the essential quotient has order at most (p/h)ᵐ⁻¹ |
| `AJT.Weights.Path.Sharp.hyperplanes` | At every odd prime its order is at most 3ᵐ⁻² for m ≥ 2 |
| `AJT.Cosets.coset_bound` and `AJT.Cosets.coset_strict` | The common index is at most max(2ᵐ⁻¹,3ᵐ⁻²) and strictly smaller for m ≥ 5 |
| `AJT.Cosets.trivial_intersection` and `AJT.Cosets.subgroup_bound` | The corresponding finite abelian cover bounds with trivial intersection |

The earlier [proof via finite systems](Generic.lean) covers field sizes at least four other than five and seven. Its statements are listed separately.

| Theorem | Conclusion |
|---|---|
| `AJT.prime_ge_eleven` | Affine avoidance over the prime field at every prime at least eleven |
| `AJT.affine_except_five_seven` | Affine avoidance on this earlier range for arbitrary finite index types |
| `AJT.nowhere_zero_except_five_seven` | Input and output both have full support |
| `AJT.Audit.affine` and `AJT.Audit.original` | Both conclusions for `Fin n`, spelling out the row sums |
| `AJT.Audit.at_prime` | The affine prime-field conclusion with explicit row sums |

The [direct callers](Audit.lean) use `IsUnit A` for invertibility in the square matrix ring. They include dimension zero. The [source digests and axiom reports](replay.txt) record the direct replay. The final results depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no problem-specific axiom, admitted lemma, native decision oracle or assumed numerical certificate.

## The two uniform arguments

[Sharp.lean](Sharp.lean) imports the main results and reports the axioms. The [seven-element paper](../seven.pdf) uses complex weights. In Lean, [Moments](Sharp/Moments.lean) and [Surject](Sharp/Surject.lean) establish the local equations using the cosine recurrence and a scaled sine. [Continue](Sharp/Continue.lean) represents the two real components by shifts of the character. At the selected node only offset zero is used, with a strictly positive weight. Nearby, each product has positive real part, expressed by a sum over the offsets of all its factors.

[Offset](Sharp/Offset.lean) proves detection on the fibres. [Transport](Sharp/Transport.lean) uses polynomial identities on intervals to make the detection statements hold along one path. [Fibre](Sharp/Fibre.lean) removes a label and proves simultaneous detection. [PolyRank](Sharp/PolyRank.lean) and [Bound](Sharp/Bound.lean) give the count by evaluating polynomial tests of arbitrarily large bounded degree. [Line](Sharp/Line.lean) and [Seven](Sharp/Seven.lean) use a private point, two independent lists and a minimal subcover. [Field](Sharp/Field.lean) applies this at every prime in range and uses the earlier extension-field proof.

For the [coset paper](../generic.pdf), [Angles](Sharp/Angles.lean), [Block](Sharp/Block.lean), [Gram](Sharp/Gram.lean), [Cancel](Sharp/Cancel.lean) and [Family](Sharp/Family.lean) implement the construction with complementary row spaces in Proposition 3.3. [Shifts](Sharp/Shifts.lean) and [Rank](Sharp/Rank.lean) allow two deletions. [Effective](Sharp/Effective.lean) removes the sampling error, giving the [odd-prime bound](Sharp/Hyperplanes.lean) and an [independent matrix application](Sharp/Extra.lean). [Short](Sharp/Short.lean) deals with small excess, [Price](Sharp/Price.lean) and [Priced](Sharp/Priced.lean) track strictness. [Reduction](Sharp/Reduction.lean) and [Group](Sharp/Group.lean) prove the index estimate for arbitrary finite abelian groups.

The distinct bound (5/2)ᵐ⁻¹ for cosets in the seven-element paper uses an external ternary result. It is outside this verification. So are the optimality statements and the integration proof for the other ratio-three construction.

## Earlier proof using finite systems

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

The earlier count keeps all m labels. The uniform proofs above establish the sharper exponents.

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
lake env lean -DwarningAsError=true Sharp.lean
~~~

For a separate rebuild of the 70 project modules, `lake env python3 -I -B replay.py` places the new objects first on the search path and checks the import graph from [Audit.lean](Audit.lean) and [Sharp.lean](Sharp.lean). The recorded check covered the 70 modules with the same import paths and source hashes as the release. It used local compiled dependencies at the pinned revision and direct calls to `lean -j1 -DwarningAsError=true -o <output> <source>` with a separate output tree on `LEAN_PATH`. The large integer certificates can take time to reduce.

## Earlier coefficient implications

[Certificate.lean](Certificate.lean) uses Mathlib’s combinatorial Nullstellensatz. The theorem `AJT.Coefficient.affine_of_coeff` proves the implication for positive powers of every input and row form over any field. Given a nonzero top coefficient whose exponents fit the grid, it checks the degree and invariance under shifts and extracts the two nonvanishing conditions. Theorem `nowhere_zero_of_coeff` specializes this to the whole finite field and forbidden value zero. Theorem `affine_of_doubled` starts with the row coefficient and equal cardinalities in equation (1.1) of the [cyclic flats paper](../cyclic.pdf).

These three implications assume a coefficient. General existence of the doubled coefficient remains open. The affine and ordinary theorems in [Generic.lean](Generic.lean) discharge their own hypotheses without assuming such a result. The [verification record](../verification.md) describes the distinct scope of the bounded-dimension checks.
