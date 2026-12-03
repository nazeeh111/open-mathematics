# A polynomial test for continuation on the exterior-square pencil

The [pencil reduction](pencil-reduction.md) associates real rotations $R_i\in SO(6)$ to the three unitary encodings. This note tests the continuation inequality directly on the real plane sextic $\det M(p)=0$, where $M(p)=\sum_{i=0}^2p_i R_i$. It applies wherever the three pulled vectors span a plane and are pairwise nonparallel. The test below also treats kernels of dimension greater than one. All coefficients are real.

## A quartic form evaluated on the left kernel

Set
$$
 D=4p_0^2p_1^2-(p_2^2-p_0^2-p_1^2)^2,\qquad
 A_{ij}=R_iR_j^T-R_jR_i^T,
 \qquad B=\sum_{i<j}p_i^2p_j^2 A_{ij}^T A_{ij}-D I_6 .
$$
For any nonzero $w\in\ker M(p)^T$ with $D>0$, the projective split constructed from $w$ has a perfect continuation on both outcomes **if and only if $w^TBw\le0$**. The resulting full protocol takes at most three classical messages without assistance. If $w^TBw>0$, this split has a strict gap even for limits of measurements with positive partial transpose. This statement concerns the specified first measurement.

To prove the claim, normalize $w$ to unit length and put $v_i=R_i^Tw$. The relation $\sum p_i v_i=0$ gives
$$
 2p_ip_j\langle v_i,v_j\rangle=p_k^2-p_i^2-p_j^2
$$
for each permutation of the indices. The symmetric expansion of $D$ is $2\sum_{i<j}p_i^2p_j^2-\sum_i p_i^4$. Thus $D>0$ implies all coefficients are nonzero and the vectors span a real plane $L$. Orient it either way and let $J$ denote the positive quarter turn. With $s_{ij}=\langle Jv_i,v_j\rangle$ and $c_{ij}=\langle v_i,v_j\rangle$, we have
$$
 v_j=c_{ij}v_i+s_{ij}Jv_i,\quad
 v_i=c_{ij}v_j-s_{ij}Jv_j,\quad
 4p_i^2p_j^2s_{ij}^2=D .
$$
Set $n_i=R_iJv_i$. These unit vectors in $w^\perp$ describe the three output support projections in the Clifford coordinates of the [branch criterion](spin-completion.md). Indeed the three oriented output bivectors are $w\wedge n_i$. In a basis adapted to the quaternionic structure $w$, these are the traceless parts of the quaternionic line projections, with $n_i$ normalized to unit length. Reversing the common orientation complements every projection.

Applying $R_i$ and $R_j$ to the first two decompositions and subtracting cancels $c_{ij}w$. It gives $A_{ij}w=s_{ij}(n_i+n_j)$. For a simple relative spectrum, each skew matrix $A_{ij}$ has rank two, since the relative exterior rotation has four signed eigenvectors and one ordinary rotation block. Neither simplicity nor this rank count is needed in the identity. Sum the three squared norms and use
$$
 \sum_{i<j}\|n_i+n_j\|^2=3+\|n_0+n_1+n_2\|^2 .
$$
Restoring the length of $w$, the squared score is therefore exactly
$$
 \|n_0+n_1+n_2\|^2
 =1+\frac{4w^TBw}{D\,w^Tw}.
$$
The branch criterion puts its threshold at one, proving the assertion.

## Eliminating the kernel vector

At rank five set $H=\operatorname{adj}(M)^T\operatorname{adj}(M)$. It is a positive multiple of the orthogonal projector onto $\ker M^T$. Hence the homogeneous polynomial $h=\operatorname{tr}(BH)$ of degree fourteen gives the sign of the score minus its threshold. The three scalar conditions $\det M=0$, $D>0$, $h<0$ alone characterize a strictly subcritical rank-five witness. For $h=0$ one must separately check $\operatorname{tr}H>0$.

There is also an exact test at a rank drop. Write $C=MM^T$ and $k=\dim\ker C\ge1$. Let $H_k$ be the coefficient of $z^{k-1}$ in $\operatorname{adj}(zI+C)$. Diagonalizing $C$ gives
$$
 H_k=\left(\prod_{\lambda>0}\lambda\right)\Pi_{\ker C},
$$
with eigenvalues counted with multiplicity. On the kernel, $H_kBH_k$ therefore has the inertia of the restriction of the quadratic form $B$. Off the kernel it vanishes. There is a successful split from this kernel exactly when $H_kBH_k$ has fewer than $k$ positive eigenvalues. A negative eigenvalue gives a strictly subcritical split. The value of $k$ is the order of vanishing of $\det(zI+C)$ at zero. This includes repeated roots of the sextic and requires no choice of cofactor row.

For a fixed algebraic input these tests use only two affine variables. Indeed $D>0$ implies $p_0\ne0$, so set $p=(1,t,u)$. Ranks and real symmetric matrix inertia are decidable by polynomial signs, for example by real-root counting on their characteristic polynomials. Real quantifier elimination in $(t,u)$ now decides existence **for the entire pairwise-nonparallel portion of the pencil**. Equivalently, a [quadric in three correlations](pencil-quadric.md) locates the nonparallel kernels, with a quartic equation on each fixed-correlation fiber. Pair-parallel and all-parallel pulls require the original orthogonality equations. The pencil describes a family of projective first measurements, and a negative decision on that family would leave other LOCC protocols available.

## Which points must a search include?

The canonical chart has two regular roots on $(1,t,1/2)$ at which $\partial_t\det M$ is strictly negative. One has squared score in $[0.9275934,0.9275962]$, while the other has squared score in $[1.2461111,1.2461152]$. Thus even the sign of a simple determinant crossing on the same input and fiber fails to select a successful root. The verifier brackets the two roots separately and proves the rank, derivative sign and score bounds with rational intervals. [Regular root verifier](feedback-chart/pencil/check_regular.py)

A second exact strict-chart input has no real root on this fiber at all. Its monic sextic has three Sturm sign variations at each infinity. This rules out the prescribed slice as a universal search. [Empty fiber verifier](check_empty_slice.py)

One strict-chart input defeats **every forced pair node for either initiating party**, although both parties can start a successful interior protocol. At a node the two parallel pulls leave one compressed orthogonality condition. If the third pull is nonparallel the input plane is determined up to orientation. Its unnormalized bivector is $R_i^Tw\wedge R_k^Tw$, where $k$ is the third label. Lifting the bivector is linear in its entries, so each real component of the remaining overlap trace is a homogeneous quadratic in $w$. Every admissible direction must make the selected component vanish. An all-parallel direction would zero the same quadratic because its bivector is zero.

For each of the two initiating directions, the checker verifies an invertible four-by-four minor at each of the six nodes. The signed eigenspace theorem supplies nullity at least two, so the two free coordinates cover the whole kernel. In each real projective line a selected quadratic has strictly negative discriminant and nonzero leading coefficient, excluding every direction including infinity. The tangent-compression discriminants are also strictly negative. In contrast, the same input has nonparallel rank-five interior witnesses with squared scores below **0.12193092** and **0.12262122** for Alice and Bob respectively. Opposite signs of a Schur residual at each bracket's endpoints certify existence. [Exact node and interior verifier](feedback-chart/pencil/check_pair_nodes.py) · [Rational Cayley frame and pivot choices](feedback-chart/pencil/pair_nodes_fixture.json)

All inequalities that exclude the forced nodes, certify the interior sign brackets, and put the scores below threshold are strict. The fixed minors and continuous determinant lifts persist under sufficiently small changes of the normalized trace-orthogonal gates. The forced two-dimensional kernels persist by the relative spectral identities. Thus failure at all the nodes and success in the interior coexist on a relatively open set of inputs.

The same fixture also distinguishes the two initiating directions at one and the same regular parameter $p=(1,t,1/2)$, with $0.95138625<t<0.95138628$. The forward squared score lies in $[0.7999037,0.7999173]$ and the reverse squared score in $[1.3675694,1.3675905]$. Transposing every rotation transposes the pencil, leaving its *entire* determinant polynomial identical. The regular-root verifier proves uniqueness in the common bracket. Consequently even knowledge of the full determinant and the specified parameter does not determine the continuation verdict for a specified side. The left or right kernel carries operational information lost on passing to the determinant. [Direction comparison](feedback-chart/pencil/check_regular.py)

The Lean module proves the pair-vector cancellation and three-vector energy identity over real spaces. Python certifies the algebraic inputs and inequalities. The physical reduction, spectral threshold and unrestricted question are outside the Lean verification scope. [Lean source](lean/mathlib/PencilScore.lean)

Run from this problem folder:

```sh
python3 feedback-chart/pencil/check_regular.py
python3 check_empty_slice.py
python3 feedback-chart/pencil/check_pair_nodes.py
```

These calculations do not settle whether every input admits a successful first split somewhere on its full pencil.

On a negative one-way discriminant, a regular split is exactly at threshold if and only if two of its three quaternionic output supports are complementary. [Proof from the three moving planes](directional-discriminator.md#what-a-threshold-split-means-on-a-feedback-required-input)
