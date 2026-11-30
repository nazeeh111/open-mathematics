# A subcritical pencil endpoint for the strict chart fixture

The [strict-chart fixture](../README.md) has an exact isoclinic projective first measurement for which both quaternionic branches have squared score in $[0.23855644,0.23856959]$. The [quaternionic branch protocol](../../spin-completion.md) then distinguishes the original triple with at most three messages.

Run `python3 check_endpoint.py` in this directory. The standard-library checker loads the exact fixture's rational enclosures and verifies the same bound throughout the neighborhood of normalized trace-orthogonal unitary triples with first gate exactly $I$ and the other two gates within $10^{-12}$ of the fixture in each real and imaginary coordinate. An [independent certificate](../projective-continuation/) already gives a projective-first three-message protocol on the fixture. The contribution here is the exterior-square construction and its score certificate.

## Exact endpoint argument

Write the normalized gates as $I,W,V$. For a unitary $U$, choose the special-unitary lift $\nu U$ with $\nu^2$ the square root of $(\det U)^{-1}$ having positive real part, and choose $\Re\nu>0$. The checker works on the six-dimensional real space fixed by conjugate Hodge star, using the unnormalized basis whose Gram matrix is $2I$. In that basis the exterior-square actions $R_0,R_1,R_2$ are orthogonal. The chosen determinant branches, square roots, and changes of basis are enclosed by rational intervals.

Use the pencil endpoint $(1,0,-1)$. Tracelessness of the special-unitary lift of $V$ gives opposite eigenvalues $\lambda,-\lambda,\mu,-\mu$, with $\lambda\mu=\pm1$. Its exterior square has a fixed plane of dimension at least two. The certified rank-four minor of $I-R_2^T$ makes that dimension exactly two. The checker sets $w_0=1$, $w_4=t$ and solves for the four other coordinates using this minor. Thus the resulting axis $w(t)$ is fixed by $R_2^T$. Its other pull $R_1^T w(t)$ is nonparallel throughout the root bracket.

Let $L$ be the oriented real plane spanned by $w,R_1^Tw$. The [pencil reduction](../../pencil-reduction.md) associates it with a complex input plane. The inverse differential of the exterior-square representation lifts its simple bivector to a generator proportional to the traceless projector involution. For the pairs involving $W$, the pulled axes are nonparallel, so the trace–phase splitting argument in the reduction forces zero overlaps on both outcomes.

For the pair $(I,V)$, the pulled axes agree. Here the special-unitary lift $\nu_V V$ fixes the skew form represented by $w$. It therefore commutes with the quaternionic antiunitary associated to $w$. The input plane also commutes with that antiunitary, since $w\in L$. The compressed trace of $\nu_V V$ is real. The compressed trace of $V$ thus lies on a fixed real line in $\mathbb C$, whose projection onto the real axis is injective because $\Re\nu_V>0$. It suffices to zero its real part.

The checker takes the trace against the unnormalized simple bivector lift. Its real part changes sign between $t=1.65951634$ and $t=1.65951654$. Continuity gives an exact root. Multiplying the bivector by its positive normalization does not change the zero. At every point of the bracket, normalize $w$ and orient the quarter-turn $J_L$ on $L$. The checker encloses
$$
\left\|\sum_{i=0}^2 R_i J_L R_i^T w\right\|^2
$$
by the stated interval. These are the three output Clifford directions in the common quaternionic structure. Taking the complementary input projector reverses all three directions, so the squared score is unchanged.

## Optional numerical sampling

With NumPy available, run `python3 sample_pencil.py --count 25 --steps 120`. This scans real roots of three one-variable pencils, verifies the reconstructed complex projectors numerically, and reports the smallest sampled score on each input. The random inputs come from the strict spectral chart. Sampling can miss real branches and provides no proof of a uniform or universal subcritical bound.
