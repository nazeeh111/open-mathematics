# A common two-site phase on a signed graph cannot give AME(8,6)

Consider an arbitrary simple graph on eight vertices, with symmetric signed adjacency $W_{ij}\in\{0,1,-1\}$. Use the same symmetric six-by-six unit-modulus table $H$ on its edges and form
$$
\psi(x)=6^{-4}\prod_{i<j}H(x_i,x_j)^{W_{ij}}.
$$
Arbitrary local phases and local changes of basis are allowed. Even with unconstrained complex entries in $H$, **this tensor cannot have all 35 perfect balanced cuts**. This also tests non-Clifford phase choices for the six local wedge labels.

Fix distinct symbols $u,v$, put $z_r=H(u,r)\overline{H(v,r)}$, and write $s_k=\sum_{r=0}^5z_r^k$. On the row side $A$ of a balanced cut, change some labels from $v$ to $u$, indicated by $d_i=1$, and others from $u$ to $v$, indicated by $d_i=-1$. The remaining $d_i$ are zero. The overlap of the two rows is, up to a nonzero scalar,
$$
\prod_{j\notin A}s_{k_j},\qquad k_j=\sum_{i\in A}W_{ij}d_i.
$$
Column-internal interactions cancel. Here $s_0=6$ and $s_{-k}=\overline{s_k}$. With a single change, an overlap cannot vanish if there is no crossing edge incident to it; otherwise vanishing forces $s_1=0$.

For each $p=2,3$ some balanced cross matrix $W_{A,A^c}$ is singular modulo $p$. Otherwise the quadratic phase $p^{-4}\exp(2\pi i\sum_{i<j}W_{ij}x_ix_j/p)$ over eight $p$-level sites would have all balanced cuts perfect by finite-field character orthogonality. Neither prime dimension admits this: the product of local positive operators $I-F_i$ swapping two copies would have expectation $\sum_s(-1)^s\binom8s p^{-\min(s,8-s)}$, which is $-13/8$ and $-32/81$ respectively.

Choose a nonzero left kernel vector at a singular binary cut. Use its support for the changes; the signs of these changes are free. Every $k_j$ is even. For support size less than four this gives $k_j\in\{0,\pm2\}$. For size four, a crossing column with four edges forbids only two of the sixteen sign assignments if we wish to avoid $\pm4$. There are at most four columns, so an assignment avoiding $\pm4$ everywhere exists. Row orthogonality then forces $s_2=0$ (or is impossible already if all $k_j=0$). At a singular ternary cut, lift a nonzero left kernel vector to $d_i\in\{-1,0,1\}$. Every $k_j$ is divisible by three and has magnitude at most four, so the same argument forces $s_3=0$.

We have shown $s_1=s_2=s_3=0$ for **every** pair of distinct rows of $H$. Newton's identities give $e_1=e_2=e_3=0$ for the elementary symmetric functions of their six ratios. Unit modulus gives $e_{6-k}=e_6\overline{e_k}$, so $e_4=e_5=0$ too. The ratios are therefore the six distinct roots of $t^6+e_6=0$. Normalize each row of $H$ by its value in column zero, which only rotates each ratio multiset. Each rotated hexagon contains one, hence consists of all sixth roots of unity and has product $-1$. The ratio products for rows one to two and two to three multiply to the ratio product for rows one to three, contradicting $(-1)^2\ne-1$.

Genuinely edge-dependent complex phase tables and interactions involving three or more sites lie outside this argument. For arbitrary **real sign** edge tables, even a single cut fails: after removing internal phases the rows are products of four length-six sign vectors. Assign to each row the four signs given by their coordinate products. Two rows with the same signature have local Hamming distances all even. A zero length-six sign overlap would require distance three. Thus such rows cannot be orthogonal, and there are only 16 signatures for 1,296 rows.

## Arbitrary magnitudes on factors of at most four sites

The AME obstruction also applies when the phase kernels above are accompanied by arbitrary local magnitude factors, each acting on at most four sites. More generally, let $P$ be the outcome distribution of an AME in any product basis and $U$ the uniform distribution on the $6^8$ outcomes. For any strictly positive distribution $Q$ proportional to a product of functions on at most four sites,
$$
D(P\Vert Q)=D(P\Vert U)+D(U\Vert Q).
$$
Indeed $\log Q$ is a constant plus a sum of functions on at most four sites. Each has identical expectation under $P$ and $U$. Substituting this into the definition of relative entropy gives the identity, including for $P$ with zeros.

In particular if $P$ itself factors on at most four sites, it must equal $U$. A zero local factor would already contradict strict positivity of the corresponding marginal, so we can take $Q=P$ and invoke nonnegativity and the equality case of relative entropy. Consequently **no product of arbitrary real amplitude factors on triples, pairs and single sites can be AME(8,6)**: its magnitude would have to be flat, leaving the three-site signs ruled out by the [Hadamard rank bound](wedge-hadamard.md). This last statement uses all of the AME marginal requirements to deduce flatness. It does not bound one cut for a general nonflat tensor.
