# An exact LOCC criterion on quaternionic qubit–ququart branches

Let $q_0,q_1,q_2\in\mathbb H^2$ be unit quaternionic columns, pairwise orthogonal over the reals. Let $T_i$ be their complex $4$-by-$2$ isometric representations. The normalized states with coefficient matrices $T_i/\sqrt2$ are mutually orthogonal on Alice's qubit and Bob's ququart. Write their Bob support projectors as $P_i=(I+n_i\cdot\Gamma)/2$, with unit $n_i\in\mathbb R^5$ in the [Clifford coordinates](spin-branch.md), and set $N=n_0+n_1+n_2$.

**Theorem.** Perfect discrimination of these three states by measurements with positive partial transpose (PPT), by separable measurements, by unrestricted two-way LOCC, and by LOCC with at most two classical messages are all equivalent to $\|N\|\le1$. The finite protocol uses no additional shared entanglement. If $\|N\|>1$, success stays strictly below one even for limits of PPT measurements. At $\|N\|=1$, one message from Alice to Bob suffices. For $\|N\|<1$, the protocol below uses Bob’s binary measurement, a message from Bob, Alice’s projective measurement in the specified basis, and a final message allowing Bob to read the label. The two-message upper bound does not assert that both messages are necessary on every such branch.

The [sharp detector bound](spin-branch.md) and its [PPT consequence](branch-detector.md) prove the negative direction. The same branch analysis gives the Alice-first one-way statement at equality. The positive direction follows from a sign change along a line of Bob effects.

## A sufficient equation for Bob's effect

For a positive quaternionic Hermitian effect $F$ on Bob, put $g_i=q_i^*Fq_i$ and $a_{ij}=q_i^*Fq_j$. The $g_i$ are real. Require $\Re a_{ij}=0$ for the three distinct pairs, so the filter preserves orthogonality. Consider the real cubic
$$
 D(F)=g_0g_1g_2-g_0|a_{12}|^2-g_1|a_{02}|^2-g_2|a_{01}|^2.
$$
The three columns $\sqrt F q_i$ lie in a quaternionic space of dimension at most two. Their Gram matrix therefore satisfies
$$
 D(F)+2\Re(a_{01}a_{12}\overline{a_{02}})=0 .
$$
For instance when $g_0>0$, subtract the projections onto $\sqrt F q_0$ from the other two columns. Their residual Gram matrix has rank at most one. Equating the product of its two diagonal entries to the squared norm of its off-diagonal entry, clearing $g_0$, and using cyclic invariance of the real part gives the displayed identity. When $g_0=0$ the entire first row and column vanish and the identity is immediate.

If $D(F)=0$, the three purely imaginary quaternions $a_{01},a_{02},a_{12}$ are coplanar as vectors in $\mathbb R^3$: the real part of the displayed triple product is their signed scalar triple product. Choose a qubit Bloch direction perpendicular to their span. In the complex two-by-two representation of an imaginary quaternion, its two diagonal expectations in that basis vanish, since they are proportional to the dot product with the two opposite Bloch vectors. Thus, after Bob applies $\sqrt F$, each outcome of Alice's corresponding conjugate-basis measurement leaves mutually orthogonal Bob vectors. Bob can read the label after receiving that outcome. A vanished input vector is simply absent from the outcome, and an outcome of zero probability on every input may be discarded.

## Constructing both outcomes

Choose a nonzero traceless quaternionic Hermitian matrix $H$ with $\Re(q_i^*Hq_j)=0$ for $i<j$. This is possible because the traceless space has real dimension five and there are at most three real homogeneous equations. Its eigenvalues are $h,-h$ with $h>0$ over $\mathbb H$. The segment $F(t)=I+tH$, $-1/h\le t\le1/h$, is positive throughout, and both endpoints have quaternionic rank one. Every point preserves the real orthogonality of the three columns.

At the center,
$$
 D(I)=1-\sum_{i<j}|q_i^*q_j|^2=\frac{1-\|N\|^2}{4}.
$$
Indeed $|q_i^*q_j|^2=(1+n_i\cdot n_j)/2$. At either endpoint, rank one gives $|a_{ij}|^2=g_i g_j$ for every pair, so $D(F)=-2g_0g_1g_2\le0$. For $\|N\|<1$ the intermediate value theorem now gives a root on each side of zero, $t_-<0<t_+$. Use Bob effects
$$
 \frac{t_+}{t_+-t_-}F(t_-),\qquad
 \frac{-t_-}{t_+-t_-}F(t_+).
$$
Both are positive and their sum is $I$. Positive scaling preserves the zero of the cubic and all overlap equations. This proves the protocol. It also gives a finite specification for algebraic input: choose $H$ by linear algebra and solve a real polynomial of degree at most three on each indicated interval. Exact discrimination uses the resulting effects directly. It requires no infinite-round limit.

## Reading the threshold from a qubit–qutrit Gram matrix

Stack the complex isometries horizontally as $Y=[T_0\ T_1\ T_2]$, and set $G=Y^*Y$. View $G$ as a positive operator on the three-dimensional label space tensored with Alice's qubit. Its qubit partial trace is $2I_3$. On two-by-two matrices, conjugating the transpose by the Pauli $Y$ matrix implements $X\mapsto\operatorname{tr}(X)I-X$. Hence $G$ has positive partial transpose exactly when $2I_6-G$ is positive. Its largest eigenvalue equals that of $YY^*=\sum_iP_i$, namely $(3+\|N\|)/2$. Thus the threshold is equivalently positivity of the partial transpose of $G$, or separability of the normalized Gram operator $G/6$ across label and qubit. The last equivalence uses the two-by-three separability theorem. [Horodecki, Horodecki and Horodecki](https://arxiv.org/abs/quant-ph/9605038)

This Gram operator acts on a different space from the physical discrimination POVM. The equivalence to successful discrimination above uses the quaternionic hypotheses.

## Checking the hypothesis on a branch of a general input

The conditional isometries can have the required symmetry even if the original gates were not supplied in quaternion coordinates. Here is a test using only the complex $2\times2$ matrices $A_{ij}=T_i^*T_j$. The branch orthogonality hypothesis makes them traceless. For each nonzero $A_{ij}$, check whether $A_{ij}^*=-\eta_{ij}A_{ij}$ for a scalar $\eta_{ij}$ (necessarily of modulus one). Retain the branch if such scalars exist and are consistent with $\eta_{ij}=z_j/z_i$ for three phases $z_i$. When all three edges are present, consistency is just $\eta_{01}\eta_{12}=\eta_{02}$; a missing edge imposes no condition.

To see sufficiency, multiply each $T_i$ by a square root of $z_i$. This leaves each physical hypothesis unchanged and makes every off-diagonal Gram block traceless and anti-Hermitian. Each such qubit block commutes with the standard qubit antiunitary $J=(iY)K$ squaring to $-I$; the diagonal blocks are identities. Hence $Y_{\rm col}^*Y_{\rm col}$, for $Y_{\rm col}=[T_0\ T_1\ T_2]$ using the rephased columns, commutes with $J\oplus J\oplus J$. The rule $Y_{\rm col}v\mapsto Y_{\rm col}(J\oplus J\oplus J)v$ gives a well-defined norm-preserving antiunitary on the column space and squares to $-I$. Its orthogonal complement in $\mathbb C^4$ has even dimension, so it extends there by pairing basis vectors. This identifies the branch with three columns in $\mathbb H^2$. Conversely, in a quaternionic representation every traceless relative Gram block is anti-Hermitian, so undoing the individual phases gives the stated test. For a recognized branch one can use $\|\sum_i T_iT_i^*\|_{\rm op}\le2$ directly, without constructing the five-dimensional coordinates.

## Consequence for the original ququart question

For an original triple commuting with a common Kramers antiunitary, let $\mathcal K$ and $R_i$ be as in the [first-plane spectral test](spin-branch.md). A quaternionic binary projective first measurement with a successful continuation exists exactly when
$$
 \min_{\|n\|=1,\ n\in\mathcal K}\|(R_0+R_1+R_2)n\|\le1 .
$$
The complementary branch replaces $n$ by $-n$ and has the same norm. A successful choice therefore gives an exact protocol on the original triple with at most three classical messages. Apply the test also to the inverse encodings for the other initiating party. If the test fails in both directions, the obstruction concerns quaternionic first planes. A [known rational example](spin-continuation/) succeeds with a different first plane.

The [rational subcritical fixture](spin-subcritical.py) has $\|N\|^2<4/5$ throughout the admissible projector circles in both directions. It admits no one-way protocol because the one-way test requires equality at one. Every admissible quaternionic first projector on that input has the finite continuation just proved.

For that fixture, exactly three messages are needed when the first measurement is required to be a quaternionic projective measurement. If Bob could send just one reply, a rank-one refinement would have to exclude a label on every outcome because Alice's conditional support is a qubit. The Kramers conjugate of such a Bob ray is its orthogonal partner on the excluded label's complementary quaternionic line. Averaging the entire reply POVM with its conjugate would therefore sum scalar multiples of the three complementary support projectors to the identity. This requires zero in the convex hull of the three support Bloch vectors. The checker proves that those vectors are linearly independent for every admissible first plane in either direction by testing the ten cubic minors on each projector circle. A general first measurement remains outside this three-message lower bound.

A [worked family](spin-transition.md) gives the two Bob effects and terminal Alice axes directly, and shows where the same fixed first plane changes from solvable to PPT-indistinguishable.
