# Lean verification of ternary-product support rigidity

The signed product is $X=ue-v^\dagger f$, $Y=ve+u^\dagger f$, with Laurent reversal $a^\dagger(z)=a(z^{-1})$. The input predicates quantify over finitely supported integer polynomials on arbitrary integer exponents. Complementarity means that the full Laurent norm is a constant monomial. A binary output starts at a specified integer, contains exactly $n$ signs, and vanishes outside that interval. The two output starts may differ. This formalizes the support theorem in [Binary outputs of a ternary complementary product](../ternary-product.md).

## Signed Laurent statement

[TernaryProductLaurent.lean](TernaryProductLaurent.lean) proves the following over mathlib's ordinary integer-exponent group algebra.

- `normProduct` proves that the combined norm of the two signed outputs is the product of the two input norms.
- `support_counting` proves the exact output supports and uniqueness of each raw contribution to an occupied position. A support sum cannot have more sites than the size of the Cartesian product. The sum of all four bounds is exactly the combined output weight, since each actual coefficient is ternary. Equality forces the two contribution sets in each output to be disjoint and both index-addition maps to be injective on their source sets.
- `binary_support_rigidity` proves that the two inner supports coincide after translation, as do the first outer support and the reversal of the second outer support after translation. If the output starts are $a,b$, the two shifts are $a-b$ and $a+b+n-1$. The hypotheses are the ternary coefficient conditions, nontrivial complementary input pairs, and the two equal-length positive binary output intervals.
- `binary_weight_factors` obtains natural numbers $i,j$ with weights $2i,2j$ and $n=2ij$. At $n=2p$ for any prime $p$, `twice_prime` proves that at least one input has weight two.

For the support argument the kernel checks a two-ended parity proof. Shift one inner and one outer row so the two output intervals agree. Their signed inverse equation is $u^\dagger X+v^\dagger Y=w_i e$. At the greatest support discrepancy $d$, consider the coefficient of exponent $a-d$ with $a$ the least output index. The term from $d$ is odd. Terms from lower indices vanish and those from larger indices sum to even numbers. Thus $a-d$ cannot be below the least exponent of $e$. Exact support coverage then requires the discrepancy to be at the least exponent of the union of the two inner supports. Reversing every Laurent row requires it also to be at that union's greatest exponent. A discrepancy on such a singleton would give inner weight at most one. A factor exchange, a sign change and a reversal handle the case of an empty first outer row. Applying the theorem also to $(X,Y^\dagger)$ gives the other support equality.

The proofs use Lean 4.19.0 and [mathlib revision c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). From a checkout of this mathlib revision with its pinned dependencies, set `proof` to the absolute path of the Laurent Lean file. These commands build the imports and check the proof with warnings treated as errors.

~~~sh
lake build +Mathlib.Algebra.MonoidAlgebra.MapDomain:olean +Mathlib.Algebra.MonoidAlgebra.Support:olean +Mathlib.Tactic.Ring:olean +Mathlib.Tactic.Linarith:olean +Mathlib.Data.Int.Interval:olean +Mathlib.Data.Nat.Prime.Defs:olean
lake env lean -DwarningAsError=true "$proof"
~~~

## Independent ordinary-coefficient proof

[TernaryProduct.lean](TernaryProduct.lean) uses only Lean's standard library and two existing local modules. Its `normalized_binary` proves the inner support equality in nonnegative normalized coordinates, starting with the ordinary nonwrapping correlation predicate and the two actual signed integer convolutions. Reduction modulo two gives a padded determinant identity. All its coefficients strictly below the center vanish by complementary autocorrelation. A proved least-coefficient lemma shows that multiplication by the common output with constant coefficient one detects the first differing support position. This version assumes the aligned inner rows each start with a sign and that the two output intervals start at zero. The Laurent version proves the shifts and noncancellation separately for arbitrary starts.

Replay the ordinary-coefficient proof from this directory with the pinned Lean toolchain.

~~~sh
export LEAN_PATH=.
lean -DwarningAsError=true -o Golay.olean Golay.lean
lean -DwarningAsError=true -o SelectorIdentity.olean SelectorIdentity.lean
lean -DwarningAsError=true TernaryProduct.lean
~~~

The Laurent results depend on `propext`, `Classical.choice` and `Quot.sound`. The independent normalized theorem uses `propext` and `Quot.sound`. All proofs use kernel checking without unproved problem-specific assumptions. The mixed-radix compression, the weight-ten tiling descent, and the all-length Golay conjecture lie beyond these formal theorems.
