# Parity-swapped bilinear extensions

This test considers the dimension-100 module $V$ and the rank-three group $H$ of the [class-nine construction](bilinear_residual.md). Replace its central output space by the two-dimensional permutation module $W=\mathbb F_2[H/K]$ for an index-two subgroup $K$, with the nontrivial coset interchanging the coordinates. The group acts on $(v,z)\in V\times W$ by $(hv,hz)$ with no additional displacement. The multiplication in $V\times W$ is determined by an $H$-equivariant bilinear form $f:V\times V\to W$. We check whether this construction can reach class ten.

Write $t$ for a marked involution outside $K$. The two coordinates of $f$ are determined by the $K$-invariant scalar form $f_0$ in its first coordinate, via $f_1(u,v)=f_0(tu,tv)$. The cyclic vector $e$ and $te$ generate the two $K$-orbits needed to span $V$. If $g=kt^p$ with $k\in K$ and $p\in\{0,1\}$, then
$$
  f_0(ge,v)=\lambda_p(k^{-1}v),\qquad
  \lambda_p(v)=f_0(t^p e,v).
$$
Start with two independent symbolic functionals on $V$. For each relation in the first argument, testing at $e,te$ suffices, because the relation span is $K$-stable and the second argument is spanned by their $K$-translates. The square-one condition on the lifted marker $e$ imposes $f_0(e,e)=f_0(te,te)=0$.

The projection of an eighth lower-central element to the base $V\rtimes H$ lies in $I^7V$, and $H$ acts trivially on that layer. Commuting any lift of such an element with a complementary marker therefore contributes only an output in $(1+t)W$. Such outputs cannot contribute in degree ten, since $(1+t)^2=0$ on $W$. Commuting the lift with the first marker contributes the skew output $f(w,e)+f(e,w)$ for $w\in I^7V$. The only possible degree-ten values are consequently its images under $1+t$. Testing on $e$ suffices by equivariance, since $V$ is cyclic and every $w\in I^7V$ is $H$-fixed.

The [verifier](parity_bilinear.py) checks the three nonzero parity weights up to permuting the marked generators. The $K$-invariant scalar form spaces have dimensions 146, 140 and 136. Every degree-ten evaluation has rank zero using $K$-invariance alone. The marker equations leave this rank unchanged. The square-one pair equations are therefore unnecessary for this obstruction. Thus this split parity-action bilinear construction has no class-ten witness. The calculation concerns this specified output and action. It leaves other extensions and the nilpotency class of $G_4$ open.
