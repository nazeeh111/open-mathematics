# Affine symmetries of the agreement patterns at twice an odd length

Let $n=2m>2$ with $m$ odd. Write $S_i=[A_i=B_i]$ and $T_i=[A_i=B_{n-1-i}]$ for a binary aperiodic Golay pair. An affine index permutation $g(i)=ui+b\pmod n$, with $u$ a unit, is a *signed symmetry* of a binary mask if it fixes the mask or exchanges it with its bitwise complement.

**Theorem.** The two masks have exactly the same signed affine symmetries. Every such permutation acts on both with the same sign, complementing the masks precisely when $b$ is odd. For each multiplier $u$ there is at most one translation part $b$, and it satisfies $2b=u-1\pmod n$. In particular the only signed affine reflection is $i\mapsto n-1-i$, which complements both masks. Neither mask has a nonidentity signed cyclic shift.

**Proof.** Write $J=1+z+\cdots+z^{n-1}$ over the binary field. In $R=\mathbb F_2[z]/J$ the [odd-half polynomial identity](odd-fold.md) gives $ST=z^{n-1}$. Since $z^n=1$ in $R$, both masks are units there. Two masks are equal in $R$ exactly when they agree or are bitwise complements, as they have degree at most $n-1$. A signed translation of a mask by $t$ would thus give $z^t=1$ in $R$ by cancellation. For $0<t<n-1$ the degree of $z^t+1$ is too small. For $t=n-1$ its coefficient at $z$ differs from that of $J$. This proves the claim about shifts and the uniqueness of $b$ over $u$.

The usual reflection $r(i)=-1-i$ complements $S$ by the [mirror rule](paper.pdf). If $g$ is a signed symmetry of $S$, then $rgr$ is another one with the same multiplier, so $rgr=g$. Comparing translations gives $2b=u-1$. Represent the action on cyclic masks by $gF=z^b F(z^u)$. This formula acts on $R$: the substitution permutes exponents of $J$ in the cyclic group ring, preserving its ideal. Now
$$
(gS)(gT)=z^{2b+u(n-1)}=z^{n-1}=ST\quad\text{in }R.
$$
Cancellation of $gS=S$ as units gives $gT=T$ in $R$. The argument is symmetric in $S,T$. It also shows that $r$ is the only allowed lift of the multiplier $-1$.

Modulo $m$, the permutation fixes the residue $(m-1)/2$, by the formula for $2b$. The two indices in that residue class modulo $n$ are mirror partners of opposite parity. Both masks take opposite values on these indices. An odd unit $u$ preserves their parities when $b$ is even and exchanges them when $b$ is odd. This determines the sign on both masks. $\square$

A second consequence of the ordinary selector identity is that [neither row’s antipodal products can equal their reversal](antipodal-asymmetry.md).

**Prime-power half-lengths.** If $m$ is an odd prime power, its unit group, hence also the unit group modulo $2m$, is cyclic. The signed symmetry group embeds there by $g\mapsto u$. Its unique involution is $r$. Its subgroup fixing the masks has odd order, since a nontrivial even-order subgroup would contain $r$. The full group is the direct product of this odd subgroup and $\langle r\rangle$. In particular no unit of order divisible by four can occur as a signed multiplier, even when the cyclic shift is arbitrary.

At $n=202$ and $226$ any nontrivial odd subgroup would contain one of order five or seven, respectively. Its generator has even translation part by the sign rule, so it has an integral center since $\gcd(u-1,n)=2$. The [unrestricted-partner selector enumeration](length164/centered_multiplier.md) rules out each such subgroup. For these two lengths the signed affine symmetry group of either selector of any putative pair therefore consists exactly of the identity and $r$.

For the original sign rows, a further consequence is that every such $g$ preserves $A_iA_{r(i)}$ and $B_iB_{r(i)}$. Indeed the signs $A_iB_i$ and $A_iB_{r(i)}$ transform with the same sign. Their product is $B_iB_{r(i)}$. Taking the product of $A_iB_i$ at $i$ and at its reflection gives the claim for $A$ as well. These restrictions apply to agreement and mirror products without requiring either sign row to be invariant under $g$.

## Lean 4 verification

The [formal proof](lean/OddAffineSymmetry.lean) starts from binary row entries and cancellation at every nonzero ordinary lag. It derives the cyclic convolution, excludes all signed nonidentity translations, proves the constraint on the affine translation part, and proves equivalence of the affine actions on the two selectors for each prescribed sign. The residue permutation assumption specifies the affine map under test. The prime-power group-order consequence, the mirror products of the original sign rows and the finite counts are proved separately above. Rebuild the dependencies from the [odd-fold replay](odd-fold.md), then run from the problem folder:

~~~sh
(cd lean && LEAN_PATH=. lean -DwarningAsError=true OddAffineSymmetry.lean)
~~~
