# A conditional characteristic-13 route

This folder verifies the representation and complement conditions for a possible counterexample. The [alternating-column theorem](../../alternating-column-obstruction.md) now excludes this construction for every abelian 13-kernel.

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

## Necessary conditions before the alternating-column obstruction

The [coset-norm lemma](../../coset-norms.md) excludes a split elementary-kernel extension. For a nonsplit one it forces all base norm operators to vanish, hence makes the thirteenth power F(v) independent of the chosen lift of v. One further reduction is immediate: F takes values in M^V. Indeed conjugation by any lift of another translation leaves v unchanged, and lift independence makes its action fix F(v). Moreover F is S-equivariant and F(av)=aF(v) for a∈F13, by taking powers of one lift.

The earlier search sought to realize such a power statistic with F zero on singular matrices and nonzero somewhere invertible. The existing augmentation argument gives class at most thirteen for the full preimage of V. Class below thirteen is regular and cannot separate rank-one generators from a full-rank translation. Thus the proposed elementary nonsplit construction must have class exactly thirteen. The computations here establish the conditional route, not its realization.

The [splitting-automorphism class bound](../../coset-norms.md#a-deeper-necessary-sylow-layer) shows that any such full Sylow preimage must have class at least 25 and that the elementary kernel has dimension at least 14.

The [determinant law and layer bounds](determinant-law.md) strengthen the elementary-kernel dimension bound to **2,052**. The thirteenth-power function must factor as the determinant times a homogeneous quadratic.

The extension over the linear complement always splits. The extension class restricted to $S$ restricts trivially to its Sylow subgroup of order thirteen, since the bad-power law gives an order-thirteen lift of its generator. Corestriction composed with restriction acts by $[S:C_{13}]=84$, a unit in characteristic thirteen, on $H^2(S,M)$. Thus the class on $S$ is zero. The local alternating-column theorem also handles extensions without a section over the affine group.

An [explicit base realization](polynomial-model/README.md) attains a determinant-times-quadratic power function. Its bad lifts prevent it from giving a counterexample. An [interpolation argument](polynomial-model/interpolation.md) also rules out lower-degree corrections linear in the translation parameter for the specified scalar lifts.

## The rank test is also necessary for elementary kernels

Let $E$ be **any** extension of this $C=U^{11}\rtimes S$ by an elementary abelian 13-group. Then $E$ is a counterexample to Kourovka 20.49 **if and only if** some order-169 element exists and every order-169 element lies above an invertible base matrix. The sufficiency was proved above. For the converse consider where a high-order element can lie.

If there is no element of order 169 then $E$ has exponent 546, since its Sylow 13-subgroups have exponent at most 169 and $S$ has exponent 546. Any two elements projecting to a generating pair of $S$ then generate a subgroup of that exponent. If an element $x$ of order 169 projects to a nonidentity element of $S$, that image is a transvection. Choose $y$ projecting to an opposite transvection. A nontrivial transvection generates its entire root subgroup over the prime field, and the upper and lower root subgroups generate $S$. Thus $\langle x,y\rangle$ supplies all the prime-to-13 exponent from $S$, and $x$ supplies the full 13-part.

It remains to consider the case where all order-169 elements project into the base. Every lift over $Vh$ for an order-13 transvection $h$ then has thirteenth power one. The [coset-norm lemma](../../coset-norms.md) gives lift independence of $F(A)$ for every translation. Suppose some singular $A$ has $F(A)\ne0$. Choose $w\ne0$ with $Aw=0$; the subgroup
$$
 C_w=\{(B,s):Bw=0\}\cong U^{10}\rtimes S
$$
contains $A$ and is generated by two elements. To verify generation, choose two generators of $S$ and equip them with ten translation-column pairs independent modulo the evaluated cocycle space; the quotient has dimension ten as computed above. If the generated group met $U^{10}$ in a proper submodule, there would be a nonzero equivariant row $U^{10}\to U$ killing that intersection, by simplicity and the endomorphism-field computation. The row image of the group in $U\rtimes S$ would then project isomorphically onto $S$, so would be a cocycle graph, contradicting independence. This proves the claim.

Lift these two generators of $C_w$ to $E$. Their subgroup contains a lift of $A$, of order 169 by lift independence, and projects onto $S$. It therefore has the full exponent of $E$. This proves necessity, including extensions whose thirteenth powers over nonbase elements were not specified in advance. In particular, in the [explicit polynomial model](polynomial-model/README.md) the computed bad element together with an opposite transvection already gives a full-exponent pair.

### Arbitrary abelian 13-kernels

For this same quotient $C$, let $K$ be any finite abelian 13-kernel. If $K$ is nontrivial, write $13^b=\exp K$. Then $E$ is a counterexample **if and only if** it has an element of order $13^{b+1}$ and every element of this order lies above an invertible translation. In particular **every split abelian 13-kernel extension of $C$ has a full-exponent pair**. For the trivial kernel a pair generating the linear complement already suffices.

The possible 13-exponents of $E$ are $13^b$ and $13^{b+1}$ since the Sylow 13-subgroups of $C$ have exponent thirteen. In the first case take a Klein four group in the linear complement. A Sylow 2-subgroup of its preimage in $E$ maps isomorphically to it. On the nonzero vector space $13^{b-1}K$ over $\mathbf F_{13}$, the two commuting involutions diagonalize simultaneously. Each scalar character has a nontrivial kernel, so some nonidentity involution $h$ fixes a nonzero vector $v$. Choose $k_0\in K$ mapping to $v$ by multiplication by $13^{b-1}$. Then $k=(k_0+h(k_0))/2$ is also such a lift and is fixed by $h$ (division by two is defined on $K$). Thus $kh$ has order $2\cdot13^b$. Pair it with a lift of a generating mate of $h$ in $S$ to attain all prime-to-13 factors as well. The [maximal subgroup and generating-mate check](maximals.g) verifies the Klein four and mate assertions.

In the second case put $N=K[13^{b-1}]$. The kernel of $E/N\to C$ is elementary abelian. For any 13-element $x$ of $E$, $x^{13}\in K$, so $xN$ has order 169 if and only if $x$ has order $13^{b+1}$. Every 13-element of $E/N$ lifts to a 13-element since $N$ is a 13-group. Full-exponent pairs are therefore equivalent in $E$ and $E/N$: prime-to-13 parts agree under the quotient, and a Sylow 13-subgroup of the subgroup generated by any two lifts maps onto one in the image. Apply the elementary criterion above. For a split extension, the reduced extension is still split, and the coset-norm lemma excludes separation. The same positive conclusion holds if the reduced extension splits just over the matrix base: under separation each translation power is independent of the lift, and the base section supplies lifts killed by thirteen.

The [general affine extension theorem](../../abelian-kernel-crowns.md) gives the base-splitting result for arbitrary modules satisfying the Sylow exponent condition, and the exact translation-support criterion for semisimple modules.

The [bounded realization theorem](bounded-realization.md) reduces the elementary-kernel construction to twelve explicit linear systems. The [module matrices](output-modules/README.md) and [equation oracle](voltage-system/README.md) include standalone replay instructions. The [alternating-column argument](../../alternating-column-obstruction.md) proves that every normalized system is inconsistent.
