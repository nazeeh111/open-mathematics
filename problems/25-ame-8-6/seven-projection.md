# Can an eight-party seven-level perfect tensor be reduced to six levels?

**Orthogonal projection fails on every balanced cut**, for any AME(8,7) parent and any choices of six-dimensional local subspaces. The argument also bounds general filters and excludes an exact family of nonisometric filters on classical-code parents.

## Arbitrary parent and arbitrary local projections

Write $p$ for the probability that all eight projections succeed. Simultaneously measure the eight yes/no projections on the parent and let $X$ count rejections. Every set of at most four rejection indicators is independent Bernoulli with parameter $1/7$, by the AME marginal identities. Therefore the expectation of any polynomial in $X$ of degree at most four equals its expectation under $Y\sim\operatorname{Binomial}(8,1/7)$; expand into products of the indicators. For $R$ a set of four positive integers put $h_R(x)=\prod_{r\in R}(1-x/r)$. On integers from zero to eight,
$$
h_{\{1,2,3,8\}}(x)\le {\bf1}_{x=0}\le h_{\{1,2,3,4\}}(x).
$$
Taking expectations yields $672\le 2401p\le707$. The exact finite sums appear in [the verifier](seven_projection.py).

On any four-versus-four cut the parent flattening is $U/49$ for a $2401$-dimensional unitary $U$. Compress both sides to the selected subspaces of dimension $1296$ (complex conjugate the column subspace in the flattening convention). The row subspace and the unitary image of the column subspace intersect in dimension at least $2\cdot1296-2401=191$. Thus the compression has at least 191 singular values exactly $1/49$, its largest possible value. After normalization at least 191 marginal eigenvalues equal $1/(2401p)\ge1/707$, exceeding $1/1296$.

For a general surjective local map $F_i:\mathbb C^7\to\mathbb C^6$, first project orthogonally away from its kernel, then apply an invertible six-dimensional map. The projected flattening before normalization has squared singular values in units of $1/2401$ with sum at most 707. Removing 191 unit values leaves 1105 values summing to at most 516. For an invertible flattening its condition number is at least $\sqrt{1105/516}$. An invertible product filter turning it into a scalar unitary must have
$$
\prod_{i=1}^8\kappa(F_i)\ge\sqrt{1105/516},
$$
by submultiplicativity applied to the inverse transformation. Here $\kappa$ uses the six positive singular values. A singular flattening cannot be repaired by these invertible maps.

## Four coordinate-aligned kernels on a code parent

Suppose the parent has 2401 product-basis words such that on any four coordinates every four-symbol string occurs exactly once (an index-one orthogonal array). The amplitudes may have arbitrary phases. A kernel is aligned if it is spanned by one coordinate symbol in this presentation. **If four or more kernels are aligned, arbitrary surjective local filters cannot yield AME(8,6).**

Choose two aligned sites and contract their outputs with covectors dual to any selected surviving basis columns. This fixes one original symbol at each site, since each site's six surviving columns are independent. In an AME output this nonzero postselection would leave a pure six-party state with every two-site reduction proportional to $I_{36}$: evaluate the original four-site maximally mixed marginal on the two chosen covectors. The shortened array has 49 words and every symbol pair occurs once on every remaining pair of sites.

The two other aligned sites each delete seven of the 49 words. The deletions overlap on one word. On a pair of the four other sites the 36 surviving words therefore occupy the edges of $K_{7,7}$ outside a graph $H$ consisting of two perfect matchings sharing one edge. That shared edge is an isolated component, so $H$ has $C\ge2$ components.

Let $A,B$ be the two observed $6\times7$ frames. For generic frames let $u,v$ be kernel vectors with no zero components. Putting a scalar $t$ on each component of $H$ defines a coefficient matrix
$$
D_{ij}=u_i v_j(t_{\text{left }i}-t_{\text{right }j}).
$$
This is supported on surviving edges and satisfies $ADB^{\mathsf T}=0$, by expanding the difference into two outer products and using $Au=Bv=0$. Only constant choices give the zero matrix, so there are at least $C-1$ independent dependencies. The 36 surviving product columns span at most $37-C\le35$ dimensions. This holds also for nongeneric frames because the larger minors are polynomials that vanish on a dense set. The postselected two-site density matrix has support in this span, contradicting rank 36.

For the extended Reed–Solomon parent obtained by evaluating cubics over $\mathbb F_7$ at the seven finite points and taking the cubic coefficient at infinity, the verifier finds a choice with $C=4$ for **all 70** four-aligned patterns. The rank upper bound is then 33. It suffices to compute the zero-symbol case: for arbitrary fixed postselection symbols and deleted levels there is a unique codeword with those four prescribed coordinates. Translating by it permutes the symbols separately at each site and sends the four values to zero. The postselection at the first two sites must use surviving symbols; the translation moves their unused kernel labels as well.

The mixed-kernel general-filter case is open in this analysis. These obstructions concern dimension reduction from a seven-level parent. They do not decide unrestricted AME(8,6).

## A determinant test on arbitrary kernels for the Reed–Solomon parent

Fix the equal-positive-amplitude extended Reed–Solomon parent above. There is a proper real algebraic condition on the eight complex kernel lines, necessary for **any choice** of the invertible output maps to yield AME. In particular, almost every kernel tuple fails even with unrestricted postfiltering.

In a dense coordinate chart, choose a representative $6\times7$ frame $L_i=[I_6\mid v_i]$ at each site. Frames with the same kernel differ only by an invertible left factor. For a cut $S$ let $D_S(v)$ be the determinant of the integer-polynomial flattening of $(\bigotimes_i L_i)\sum_{w\in C}|w\rangle$, omitting the common parent amplitude $1/49$. Replacing the frames by $G_iL_i$ multiplies every balanced determinant, up to indexing signs, by the same factor $\prod_i(\det G_i)^{216}$. This follows from the determinant formula for tensor products and $6^3=216$. A normalized AME has identical singular values on every balanced cut. Hence
$$
|D_{0123}(v)|^2-|D_{0124}(v)|^2=0
$$
is necessary before *any* invertible postfiltering.

To verify this real polynomial is nonzero, take real integer columns whose entries in rows $k=0,\ldots,5$ are 1 when bit $k$ of the site mask is set and 2 otherwise. In site order the masks are $(56,20,41,31,3,55,61,49)$. All eight kernels have all seven coordinates nonzero. The [binary elimination](rs_kernel_probe.py) obtains respective ranks **1295 and 1296** modulo two. Thus the first integer determinant is even and the second odd; their squares differ as integers. The conclusion uses only the parity of the determinants, without inferring singularity over the complex numbers from singularity modulo two. The zero set of a nonzero real polynomial has Lebesgue measure zero, and the omitted chart boundary also has measure zero. Moreover every choice of real integer columns with these same parities fails for exactly the same reason. Exceptional complex kernels remain possible.
