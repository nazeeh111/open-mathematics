# Universal bilinear output with three-step augmentation

Use the dimension-100 cyclic $H$-module $V$ and cyclic vector $e$ from the [class-nine construction](bilinear_residual.md). Let $I$ be the augmentation ideal of $\mathbb F_2H$ and $T=V\otimes V$ with the diagonal action. For split equivariant bilinear output $W$ with $I^3W=0$ and a square-one first marker, the law factors through the universal module
$$
   T/(I^3T+\langle h(e\otimes e):h\in H\rangle).
$$
The [verifier](tensor_bilinear_i3.py) computes this quotient using all marked triple products of augmentation operators. As in the [two-step calculation](tensor_bilinear.md), products of the marked differences generate $I^3$ as a right ideal. Consecutively repeated marks give zero, leaving twelve operator words.

Write $D_s=1+s$ for each complementary marked generator $s$, and $S(u,v)=u\otimes v+v\otimes u$. An eighth lower-central element of the lifted group has vector component in $I^7V$, which $H$ fixes. Its commutator with the first marker is a skew value, so the first potential contribution in degree ten is $D_sS(w,e)$ for $w\in I^7V$. A second potential contribution comes from commuting the output component of a degree-eight lift with two consecutive complementary markers. This is a value of $D_sD_t$ on the output in degree eight.

For the latter test, each coordinate of $D_sD_t$ is an $H$-invariant scalar functional on the output since $I^3W=0$. After applying it the bilinear form is invariant and has the form $F(u,v)=\lambda(u^*v)$ in the quotient algebra $V$. A weight-seven simple marked commutator projects to $u\in I^6V$. Appending a complementary marker $h$ has scalar output $F(u,(1+h)u)=0$ by $I^6V\cdot I^7V=0$. Appending the first marker instead gives the second test $D_sD_tS(u,e)$ for $u\in I^6V$.

If both sets of tests vanish, the double actions vanish on all degree-eight lifts. The simple commutators normally generate the eighth lower-central subgroup. Multiplication preserves vanishing after the double action since $F(I^7V,I^7V)=0$. Conjugation by $H$ preserves it by invariance, and conjugation by a vector changes it by the double action of a top skew. The first test makes such skew outputs $H$-fixed, using equivariance and cyclicity of $V$, so they also vanish after the double action. This accounts for all degree-ten commutators because the ninth lower-central subgroup lies in the output.

The raw skew and double-action test ranks are 36 and 216. The combined relation subspace has rank 9443 in the 10000-dimensional tensor space, giving a universal quotient of dimension 557 in which both test subspaces vanish. Thus no class-ten witness exists in this split bilinear family with $I^3W=0$. This obstruction uses no pair-law equations and does not address output actions with $I^3W\ne0$, nontrivial action displacements or other multiplication laws.

Run `python3 tensor_bilinear_i3.py` to reproduce the calculation.
