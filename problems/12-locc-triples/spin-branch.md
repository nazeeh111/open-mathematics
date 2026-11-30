# A sharp detector threshold for quaternionic branches

Let $U_0,U_1,U_2$ be Hilbert–Schmidt-orthogonal unitaries on $\mathbb C^4$ commuting with the same antiunitary $\Theta$ with $\Theta^2=-I$. The corresponding states are $(I\otimes U_i)\Phi_4$. Use transposed sender coordinates. A quaternionic line is a $\Theta$-invariant complex two-plane. Suppose Alice projects onto a quaternionic line and that the branch preserves orthogonality. On that branch the normalized states have coefficient matrices $T_i/\sqrt2$, where each $T_i$ is an isometry from the Alice plane to the Bob plane $S_i=U_i\operatorname{ran}P$. Let $P_i$ project onto $S_i$.

Choose a quaternionic basis in which $\Theta=(I_2\otimes iY)K$, with $K$ complex conjugation. A real basis for the traceless Hermitian matrices commuting with $\Theta$ is
$$
(\Gamma_1,\ldots,\Gamma_5)=(X\otimes I,Z\otimes I,Y\otimes X,Y\otimes Y,Y\otimes Z).
$$
These five matrices square to $I$ and anticommute in pairs. A quaternionic line projector is therefore uniquely $(I+n\cdot\Gamma)/2$ for a unit real vector $n\in\mathbb R^5$. Write $P_i=(I+n_i\cdot\Gamma)/2$ and $N=\sum_i n_i$.

**Threshold.** The supremum of the ratio between the first Schmidt partial sum of a coherent pure-state detector input and the corresponding average output partial sum is
$$
\frac{3+\|N\|}{4}.
$$
If $\|N\|>1$, the branch has a positive error gap even under separable measurements. If $\|N\|\le1$, every partial-sum inequality in the pure-state detector test holds for all choices of detectors and priors. A [binary-filter construction](spin-completion.md) proves that this same threshold suffices for exact finite LOCC; above it the [first-index PPT obstruction](branch-detector.md) excludes even PPT discrimination.

## The detector and the error gap

The [all-rank detector bound](detector-bound.md) applied to the normalized coefficient matrices $T_i/\sqrt2$ gives
$$
\alpha=\left\|\frac12\sum_i P_i\right\|_{\mathrm{op}}=\frac{3+\|N\|}{4}.
$$
It bounds the first-index ratio above by $\alpha$, and when $\alpha\le1$ it gives every detector inequality. Here the fractional sum at index $\alpha$ is bounded by $\alpha$ times the largest eigenvalue, including when $\alpha>1$.

To attain the first-index bound, represent each quaternionic isometry $T_i$ by a unit column $q_i\in\mathbb H^2$. Choose a unit column $q$ maximizing
$$
L=\sum_i|q^*q_i|^2
 =\lambda_{\max}\!\left(\sum_i q_iq_i^*\right)
 =\frac{3+\|N\|}{2},
$$
where the equality means evaluation at the maximizing $q$. Choose unit quaternions $d_i$ such that $q^*q_i d_i=|q^*q_i|$, and let $\sqrt{p_i}=|q^*q_i|/\sqrt L$. A zero overlap may use any $d_i$ and has prior zero. Attach a normalized Bell detector with encoding $D_i$ chosen so that $D_i^T$ is the complex two-by-two unitary of $d_i$. Orthogonality of the hypotheses and $\sum_i p_i=1$ make the coherent input normalized. Its coefficient matrix, in receiver–sender ordering, is
$$
\frac12\sum_i\sqrt{p_i}\,(T_i\otimes D_i).
$$
Apply it to the unit vector $\operatorname{vec}(I_2)/\sqrt2$. The tensor-vector identity sends this vector, term by term, to $\operatorname{vec}(T_iD_i^T)/\sqrt2$. The complex Frobenius norm of a quaternionic column matrix is $\sqrt2$ times the quaternionic norm. The largest squared Schmidt coefficient of the coherent input is thus at least
$$
\frac14\left\|\sum_i\sqrt{p_i}\,q_i d_i\right\|^2
\ge \frac14\left|\sum_i\sqrt{p_i}\,q^*q_i d_i\right|^2
=\frac{3+\|N\|}{8}.
$$
The desired weighted average detector output has first Schmidt partial sum $1/2$, proving attainment of the claimed ratio.

For $\|N\|>1$, the strict violation forbids perfect separable discrimination by the [pure-to-ensemble detector argument](detector-test.md). The set of three-label separable POVMs on the fixed finite-dimensional branch is compact. Equal-prior success is continuous and equals one only if all three labels are perfectly read. Its attained maximum is therefore strictly below one. This also excludes limiting perfect LOCC success on the branch.

## The one-way spectral test

One message from Alice to Bob distinguishes this branch exactly when $\|N\|=1$. To see this, the quaternionic Gram entries
$$
a=q_0^*q_1,\qquad b=q_0^*q_2,\qquad c=q_1^*q_2
$$
are purely imaginary by orthogonality of the conditional states. For a rank-one Alice effect their complex compressions must all vanish. Each compression is proportional to the dot product of the Alice Bloch direction with the corresponding three-dimensional imaginary vector. Thus a rank-one effect exists exactly when the three imaginary vectors span at most a plane. Both antipodes work, giving an orthonormal Alice measurement. Conversely any exact Alice-first one-way measurement may be refined to rank one, since the three conditional supports on Bob must be mutually orthogonal for each Alice outcome.

The quaternionic Gram has rank at most two. Taking the Schur complement of its first diagonal entry yields a positive quaternionic two-by-two matrix of rank at most one, hence
$$
(1-|a|^2)(1-|b|^2)-|c-\bar a b|^2=0.
$$
Expansion gives $1-|a|^2-|b|^2-|c|^2+2\operatorname{Re}(a c\bar b)=0$. For purely imaginary quaternions the real part of a triple product vanishes exactly when their imaginary vectors are coplanar, including linearly dependent degeneracies. Also
$$
|q_i^*q_j|^2=\tfrac12\operatorname{tr}(P_iP_j)=\frac{1+n_i\cdot n_j}{2},
\qquad
|a|^2+|b|^2+|c|^2=\frac{3+\|N\|^2}{4}.
$$
Thus coplanarity is equivalent to $\|N\|=1$.

For the original ququart triple, let $R_i$ act on real Clifford coordinates by $U_i(n\cdot\Gamma)U_i^*=(R_i n)\cdot\Gamma$, and define
$$
\mathcal K=\{n\in\mathbb R^5:\operatorname{Re}\operatorname{tr}((n\cdot\Gamma)U_i^*U_j)=0\text{ for }i<j\}.
$$
Each trace in these equations is already real by quaternionic symmetry. The quaternionic orthogonality-preserving first projectors are exactly the unit vectors in $\mathcal K$, and their detector parameter is $\|(R_0+R_1+R_2)n\|$. Every common hollow ray $x$ of the original triple belongs to the orthogonality-preserving quaternionic line $\operatorname{span}_{\mathbb C}(x,\Theta x)$. Conversely a unit $n\in\mathcal K$ at parameter one produces a branch hollow ray, which is a hollow ray for the original triple. The [single-ray completion theorem](hollow-ray.md) then gives an Alice-first one-message protocol. Equivalently, the smallest and largest eigenvalues of
$$
\left((R_0+R_1+R_2)|_{\mathcal K}\right)^T
\left((R_0+R_1+R_2)|_{\mathcal K}\right)
$$
straddle one, allowing equality. If instead the smallest eigenvalue is strictly above one, every orthogonality-preserving quaternionic projection is unusable as the first step, even with arbitrary subsequent LOCC. This obstruction concerns the specified quaternionic projections. General effects and nonquaternionic projectors remain available for the original input.

## An exact obstruction for all effects supported on a quaternionic line

Consider the normalized quaternionic encodings $I,W,V$ with
$$
W=\frac15\begin{pmatrix}3+4\mathbf i&0\\0&-3-4\mathbf i\end{pmatrix},
\qquad
V=\frac1{494}\begin{pmatrix}
95\mathbf i-95\mathbf j&408+229\mathbf i-59\mathbf j-60\mathbf k\\
408-59\mathbf i+229\mathbf j-60\mathbf k&95\mathbf i-95\mathbf j
\end{pmatrix}.
$$
The [exact rational checker](spin-fixture.py) verifies unitarity, all three trace orthogonalities, and complex irreducibility. In both initiating directions it verifies the strict lower bound
$$
\|(R_0+R_1+R_2)n\|^2>5/4
\qquad (n\in\mathcal K,\ \|n\|=1).
$$
For the reverse direction the checker uses $I,W^*,V^*$. Swapping the parties transposes the encodings, and conjugating the entire protocol converts those transposes to the adjoints without changing any success probability.

Let $E$ be any positive trace-one first effect whose support is contained in a quaternionic line with projector $P$. The rank of $E$ may be one or two, and $E$ need not commute with $\Theta$. Use a quaternionic orthonormal frame on that line. In this frame, write $E=(I+r\cdot\sigma)/2$ and write the compression of each $U_i^*U_j$ as $a_{ij}I+i b_{ij}\cdot\sigma$ with $a_{ij}$ and $b_{ij}$ real. The normalized conditional overlap for $E$ is
$$
\operatorname{tr}(E U_i^*U_j)=a_{ij}+i r\cdot b_{ij},
$$
where the trace uses the corresponding plane compression. If the effect preserves orthogonality, then all $a_{ij}=0$, so the quaternionic projector $P$ also preserves orthogonality and its direction lies in $\mathcal K$. The strict bound above puts this plane on the greater-than-one side of the branch test. Its three vectors $b_{ij}$ therefore span $\mathbb R^3$. The overlap equations force $r=0$, hence $E=P/2$. The detector excludes perfect separable discrimination after this effect. If $E$ fails to preserve orthogonality, its conditional pure states already have a nonzero pairwise overlap, which excludes perfect discrimination by any measurement.

This is a **uniform error gap** for the stated first-measurement class. The set of pairs $(P,E)$ with $P$ a quaternionic line projector, $E\succeq0$, $\operatorname{tr}E=1$, and $PEP=E$ is compact. The normalized conditional coefficient matrices $U_i\sqrt E$ vary continuously with $E$. Maximizing equal-prior success jointly over this compact set and the compact set of separable three-label POVMs gives a maximum strictly less than one by the preceding paragraph. A general instrument with the same first effect can be simulated by retaining the positive-square-root filtered state and applying a local channel conditioned on the outcome, so it cannot improve this bound on separable continuations. For the original maximally entangled inputs every first outcome has the same probability under every label. Consequently the overall success is a weighted average of branch scores bounded by the same constant, even if the first POVM uses arbitrarily many outcomes. Taking the worse of the two directional bounds gives a single positive gap for either initiating party.

The certificate restricts the supports of the first effects. First effects of rank three or four and rank-two effects supported on nonquaternionic planes remain outside the obstruction.

## First planes exchanged by the symmetry

There are orthogonality-preserving planes outside the excluded class for every triple satisfying the quaternionic hypothesis. The following construction also makes the two outcomes equivalent for discrimination.

Fix any real unit vector $x\in\mathbb R^5$ and put $G(x)=\sum_j x_j\Gamma_j$. Seek $y\in x^\perp$ and set $J=iG(x)G(y)$. On this four-dimensional real space $J$ is Hermitian, depends linearly on $y$, and obeys $\Theta J\Theta^{-1}=-J$. For each of the three relatives $A=U_i^*U_j$, the Hermitian part of $A$ commutes with $\Theta$. Its trace pairing with $J$ is zero: the trace is real for Hermitian factors, and conjugation by the antiunitary sends it to its negative. Thus $\operatorname{tr}(JA)=0$ imposes only one real homogeneous equation on $y$, coming from the skew-Hermitian part. At most three such equations leave a nonzero solution in $x^\perp$.

Normalize $y$ to unit length. The Clifford relations give $J^2=I$. Its two signs have equal multiplicities since $\Theta$ exchanges them. The rank-two projectors $P=(I+J)/2$ and $I-P$ preserve all three orthogonalities and satisfy $\Theta P\Theta^{-1}=I-P$. In symplectic terminology these are Lagrangian planes. Applying $\Theta$ to an input frame for one plane gives a frame for the other. Since all encodings commute with $\Theta$, the two sets of conditional coefficient matrices are complex conjugate up to common changes of local bases. Complex conjugating an entire protocol, including its local Kraus operators, preserves its outcome probabilities on the conjugate ensemble. Consequently it is enough to solve one of these two branches. This construction provides no guarantee that the resulting branch is distinguishable.

For the explicit rational triple above, a [certified three-message protocol](spin-continuation/) completes this construction with ten positive-definite Bob effects and a final Alice-to-Bob message. Thus the same input exhibits the strict gap for symmetry-preserving supports and perfect discrimination with a different first plane.
