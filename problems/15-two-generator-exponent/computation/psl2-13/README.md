# A conditional characteristic-13 route

This folder verifies the representation and complement conditions for a possible counterexample. **It contains no extension witness and does not decide existence.**

Put k=F13, S=PSL2(13), U=Sym^10(k²), and V=U^11, identified with 11-by-11 matrices whose columns belong to U. Let C=V⋊S. The degree is even, so the SL2 action factors through S. The eleven-dimensional symmetric power is absolutely irreducible. Indeed in a nonzero invariant subspace choose a homogeneous polynomial of highest occurring $Y$-degree $j$. Interpolating its translates under $Y\mapsto Y+uX$ at $u\in\mathbf F_{13}$ yields the coefficient of $u^j$, a nonzero multiple of $X^{10}$. Interpolating $(X+uY)^{10}$ then gives every degree-ten monomial since all its binomial coefficients are nonzero in characteristic thirteen. This argument also works after scalar extension. The endomorphism field over $k$ is consequently $k$. Nontriviality and simplicity of S make the action faithful.

## Reproducible checks

```sh
python3 cohomology.py | diff -u cohomology.txt -
gap -r -q --nointeract maximals.g | diff -u maximals.txt -
```

The GAP output was produced with GAP 4.15.1. Python uses only the standard library. It enumerates all 1092 projective matrices using two transvections, propagates a symbolic cocycle determined by 22 generator coordinates, and imposes every one of the 2184 positive Cayley edges. The resulting dimensions are

```
dim Z¹(S,U)=12, dim B¹(S,U)=11, dim H¹(S,U)=1.
```

The GAP maximal-subgroup computation gives class orders 12, 12, 14, 78 and exponent 546=13·42. No proper subgroup of S has order divisible by both 3 and 7. Hence any subgroup attaining the full prime-to-13 exponent must project onto S: a 13-kernel cannot supply a missing factor 3 or 7.

## Why rank separation would suffice

The usual crown generator formula gives d(C)=3, since t=r=11 and s=1. There is also a direct argument that every two-generated subgroup L of C projecting onto S contains no invertible pure translation.

Fix its two generators, projecting to a generating pair a,b of S. Evaluation of cocycles on a,b embeds Z¹(S,U) into U². Its image has dimension twelve, so the quotient U²/Z¹ has dimension ten. The eleven pairs of translation columns are therefore dependent modulo this cocycle image. A nonzero coefficient vector λ yields a cocycle δ whose values on a,b equal the corresponding λ-combinations of the translation columns. The subgroup defined by Aλ=δ(s) contains both generators, hence L. Its pure translations satisfy Aλ=0; no invertible A does. This argument uses consistent cocycle/action conventions and needs no subgroup enumeration in C.

Now suppose an extension E→C by an elementary abelian 13-group M has all lifts of bad 13-elements killed by the thirteenth power, and has a lift of order 169 above some invertible base matrix. Here bad means every 13-element outside invertible base matrices. The Sylow 13-subgroups of C have exponent thirteen: on U, a transvection has (h-1)^11=0, so its cyclic norm (h-1)^12 vanishes. Thus exp(E)=169·42=7098.

A two-generated full-exponent subgroup of E would project onto S because it supplies 3 and 7, and its element of order 169 would project to an invertible translation by hypothesis. Its two-generated image in C would contradict the preceding argument. Therefore such an E really would answer the original question negatively.

## Nonsplit obstruction remains

The [coset-norm lemma](../../coset-norms.md) excludes a split elementary-kernel extension. For a nonsplit one it forces all base norm operators to vanish, hence makes the thirteenth power F(v) independent of the chosen lift of v. One further reduction is immediate: F takes values in M^V. Indeed conjugation by any lift of another translation leaves v unchanged, and lift independence makes its action fix F(v). Moreover F is S-equivariant and F(av)=aF(v) for a∈F13, by taking powers of one lift.

The remaining problem is realizing such a power statistic with F zero on singular matrices and nonzero somewhere invertible. The existing augmentation argument gives class at most thirteen for the full preimage of V. Class below thirteen is regular and cannot separate rank-one generators from a full-rank translation. Thus the proposed elementary nonsplit construction must have class exactly thirteen. The computations here establish the conditional route, not its realization.

The [splitting-automorphism class bound](../../coset-norms.md#a-deeper-necessary-sylow-layer) shows that any such full Sylow preimage must have class at least 25 and that the elementary kernel has dimension at least 14.

The [determinant law and layer bounds](determinant-law.md) strengthen the elementary-kernel dimension bound to **2,052**. The thirteenth-power function must factor as the determinant times a homogeneous quadratic.
