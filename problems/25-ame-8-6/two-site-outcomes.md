# Schmidt spectra after a two-site measurement

Let an AME(8,d) be partitioned into triples A,C and two single sites B₁,B₂. A normalized joint measurement vector u on the pair has outcome probability $1/d^2$. Write v for the resulting normalized six-site state and $s_j$ for the Schmidt coefficients of u across the measured sites. Then
$$
\lambda_{\max}(\rho_A(v))\le (\textstyle\sum_j s_j)^2/d^2\le 1/d.
$$
In particular a product outcome gives Schmidt rank at least $d^2$ across the two triples. Rank d requires a maximally entangled measurement outcome.

To prove the bound, first take a product outcome. Across the cut $AB_1\mid CB_2$ the parent coefficient matrix is a unitary divided by $d^2$. Contracting the B legs against unit product vectors gives a submatrix between isometric subspaces, with operator norm at most $1/d^2$. The conditional normalization multiplies this matrix by d. For entangled u apply its Schmidt expansion and the operator-norm triangle inequality. Squaring proves the claim. All conditional two-site marginals of v are flat by the four-site identities.

## Cases of minimum rank

If v has Schmidt rank d, all its nonzero squared Schmidt coefficients are $1/d$. Its Schmidt decomposition has the form $(V_u\otimes W_u)|\Phi_d\rangle$ with isometries into A and C. Vectorizing either isometry and dividing by $\sqrt d$ gives a four-party AME: each pair of physical sites has a flat marginal inherited from v, and the complementary pairs cover those involving the logical site.

Take two orthogonal outcomes u,v both attaining rank d. The ranges of their isometries on each triple are orthogonal. Indeed, completing to a measurement basis gives a sum of normalized branch marginals on A equal to $I_A/d$. The first branch already saturates this on its Schmidt support, and the others are positive. The same argument applies on C.

For each triple define its transition space as the span of $V_u^\dagger E_i V_v$ over operators E on any single site i of that triple (using W for C). The off-diagonal block of the four-site identity on the measured pair and one site in each triple makes the two spaces orthogonal under the nondegenerate bilinear pairing $\operatorname{Tr}(X^tY)$. Their dimensions therefore sum to at most $d^2$.

**Each transition space has dimension at least three.** To see this, let p,q be the normalized vectorizations of the two orthogonally ranged isometries on one triple, with a fourth reference site R. The vectors $E_i p$ for traceless Weyls E on the three physical sites are orthonormal by two-uniformity. The vectors $L_R q$ for all reference Weyls L are orthonormal as well. Their overlap matrix represents the transition space in a Weyl basis, up to adjoints, transpose and constant factors. The omitted identity E has zero overlap for every L by orthogonality of the isometry ranges. For each site i, summing all squared overlaps over E and L gives
$$
 d^2\operatorname{Tr}(\rho_{\overline{iR}}(p)\rho_{\overline{iR}}(q))=1.
$$
This is the two-site Weyl twirl and both remaining two-site marginals are flat. Thus the overlap matrix has squared Frobenius norm three. As an overlap of orthonormal families it has operator norm at most one, so its rank is at least three.

For d=6 each transition space consequently has dimension between 3 and 33. This restricts any pair of minimum-rank outcomes in an unrestricted candidate. A [five-site purification test](flag_extension.md) finds dimension 36 for a proposed pair derived from a four-party AME, excluding every purification of that marginal. Other measurements need not attain the minimum rank.

## A construction attaining the rank bound in dimension eleven

Over the field of eleven elements, take the normalized uniform superposition over polynomials of degree at most three, with amplitude $1/11^2$ per polynomial. Use their evaluations on A=(1,2,3), C=(4,5,8), and the last pair $(p(0),p_3)$, where $p_3$ is the cubic coefficient. Every four columns interpolate the polynomial, including when its leading coefficient is given together with three finite evaluations. This proves all the balanced marginal identities.

Measure the last pair in the entangled basis $11^{-1/2}\sum_s\exp(2\pi i j s/11)|h+5s,s\rangle$. All 121 outcomes attain Schmidt rank eleven. Indeed write $f_A,f_C$ for the monic cubics with the three roots in A,C respectively. Both have constant term five, so the selected polynomials have the unique form
$$
 p(X)=h+tX+\alpha f_A(X)+\beta f_C(X).
$$
The three homogeneous polynomials on the right are independent: $f_A-f_C$ has a nonzero quadratic coefficient. They span the kernel of $p\mapsto p(0)-5p_3$. For each t the A triple depends only on $\beta$ and the C triple only on $\alpha$. The phase from measuring the pair splits as a product because $p_3=\alpha+\beta$. Distinct t give disjoint row supports and disjoint column supports by the two evaluation kernels. The normalized flattening therefore has eleven equal nonzero singular values. The [finite check](flag_control.py) verifies the blocks and the phase separation for all j. Translation of the polynomial handles every h. This example demonstrates that the minimum-rank measurement strategy is consistent with the simultaneous balanced cuts in another dimension.

The same example also attains the product-outcome bound. More generally replace the Fourier amplitudes of the measurement vector by arbitrary normalized coefficients $w_s$ on the same pairs $(h+5s,s)$. Each of the eleven blocks now has entries $\overline{w_{\alpha+\beta}}/11$. Up to permutation this is a circulant matrix. Its singular values are $|\widehat w_k|/\sqrt{11}$ for the unitary Fourier transform, repeated across the eleven blocks. A computational outcome therefore yields rank 121, while a Bell outcome yields rank eleven. This also shows equality in the largest-eigenvalue bound for any nonnegative $w_s$ in this construction.
