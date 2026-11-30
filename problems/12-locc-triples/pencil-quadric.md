# The pencil in three pairwise correlations

For the simple irreducible inputs in the [pencil reduction](pencil-reduction.md), locating the nonparallel kernels amounts to intersecting one explicit quadric with the rank-two boundary of the real three-by-three correlation matrices. Fixing one correlation leaves an equation of degree at most four. The [continuation test](pencil-score.md) then evaluates the kernel on the chosen initiating side.

Put $F(p)=\det\sum_i p_iR_i$, $P=p_0p_1p_2$, $X_i=p_i(p_i^2-p_j^2-p_k^2)$, and $\kappa_{ij}=\operatorname{tr}(R_i^TR_j)/2$. There are unique real numbers $a_0,a_1,a_2,b$ such that
$$
 F(p)=\sum_i X_i^2-2\sum_{i<j}\kappa_{ij} X_i X_j
       +P\sum_i a_i X_i+bP^2 .
$$
In particular, four evaluations of the determinant at sign triples with $p_0=1$ determine the four remaining coefficients.

**Proof.** On the line $p_k=0$, the two signed eigenvalue pairs and one rotation pair of $R_i^TR_j$ give
$$
 F=(p_i^2-p_j^2)^2(p_i^2+2\kappa_{ij}p_i p_j+p_j^2).
$$
The first two terms of the claimed sextic agree there because $X_i=p_i(p_i^2-p_j^2)$ and $X_j=-p_j(p_i^2-p_j^2)$. The difference on the entire plane is divisible by each coordinate, hence by $P$. Its cubic quotient vanishes at the six forced nodes: the determinant has order at least two at a matrix of corank at least two, all $X_i$ vanish at the node, and $P$ vanishes simply there. Any cubic vanishing at those six points is a linear combination of $X_0,X_1,X_2,P$. Indeed on each coordinate line it is divisible by $p_i^2-p_j^2$. Its pure-cube coefficients then fix all six coefficients of the monomials $p_i p_j^2$, leaving only the multiple of $P$. The four cubics are independent by their pure-cube coefficients. At the four sign triples, the columns $1,X_0/P,X_1/P,X_2/P$ form an invertible sign matrix (their mutual dot products vanish). This also proves the recovery assertion.

For $P\ne0$, let $x_i=X_i/(2P)$. At a real singular pencil point these are exactly $v_j\cdot v_k$ for the three pulled unit vectors. Hence $|x_i|<1$ in the pairwise-nonparallel case. Their Gram determinant and the sextic yield
$$
 1+2x_0x_1x_2-x_0^2-x_1^2-x_2^2=0,
 \qquad
 4\sum_i x_i^2-8\sum_{i<j}\kappa_{ij}x_ix_j
        +2\sum_i a_i x_i+b=0 .
$$
Conversely a real solution with $|x_i|<1$ gives a positive semidefinite rank-two Gram matrix (use its principal minors). Its projective null vector $p$ is unique and has no zero coordinate, since each two-by-two principal minor is positive. Realize that Gram matrix by three planar unit vectors. Their relation with coefficients $p_i$ implies $x_i=X_i/(2P)$ by taking squared norms. The second equation then gives $F(p)=0$. Any nonzero left kernel vector of the resulting pencil, when normalized and pulled back, has the prescribed Gram matrix. The [score criterion](pencil-score.md) handles the possible multiplicity of this left kernel.

For a fixed correlation $x_0=c$ with $|c|<1$, all real solutions of the first equation form the ellipse
$$
 x_1=\cos\phi,\qquad
 x_2=c\cos\phi+\sqrt{1-c^2}\sin\phi .
$$
Substitute the rational circle parametrization $(\cos\phi,\sin\phi)=((1-u^2)/(1+u^2),2u/(1+u^2))$ into the quadric and multiply by $(1+u^2)^2$. This gives a polynomial of degree at most four. Include its projective point at infinity and discard points with a parallel pair. A whole ellipse may satisfy the quadric identically. A single prescribed fiber can also be empty. The reduction locates the full real nonparallel pencil when $c$ varies.

[check_pencil_quadric.py](check_pencil_quadric.py) reconstructs the coefficients over the quadratic field of the [empty-fiber fixture](check_empty_slice.py). It verifies the sextic identity there on the 28 lattice points $(1,t,u)$ with $t,u\ge0$, $t+u\le6$. This grid determines every polynomial of total degree at most six: successively restrict to the lines $t=0,1,\ldots,6$ and divide out the vanishing linear factor at each step. The coefficient argument above covers general inputs.
