# Two messages with a general first measurement on an open set

**Theorem.** There is a nonempty relatively open set of orthogonal maximally entangled triples in local dimension four with the following two properties.

1. One copy suffices for an exact two-message protocol. Alice uses two full-rank effects on her input. For each outcome Bob has ten rank-one effects; he sends his outcome to Alice, who identifies the label.
2. Neither party can begin with projector effects on the original four-dimensional input and achieve perfect discrimination after one reply. For each triple in the set the best equal-prior success probability of that restricted class is strictly below one.

The first effects may of course be implemented as projectors on a larger local system using a private ancilla. The restriction in the second statement concerns their effects on the input. No extra shared entanglement is used. We give a certified protocol at a specified center, prove its persistence on a neighborhood, and exclude the lower-dimensional set that permits a projective first measurement. The center itself can also be handled projectively; the separation is an existence result within its neighborhood. The argument gives no universal upper bound for arbitrary triples.

## A certificate at a rational center

Use the tag qubit as the first tensor factor and the payload qubit as the second. Let $z=(3+4i)/5$, $B=\operatorname{diag}(z,\bar z)$, and put
$$
 U_0=I_4,\qquad U_1=B\otimes Z,\qquad U_2=B^2\otimes X .
$$
The three states are $(I\otimes U_i)\Phi_4$. Put
$$
 C=\frac1{1000}\begin{pmatrix}876-i&-12-6i\\14+21i&890+6i\end{pmatrix},\qquad
 E=\begin{pmatrix}I_2&C\\C^*&I_2\end{pmatrix}.
$$
In transposed coordinates Alice's two effects are $E/2$ and $(2I-E)/2$; her physical Kraus operators are the transposes of the positive square roots. Both effects have full rank by the Schur complement $I-C^*C\succ0$. The sign unitary $J=Z\otimes I_2$ commutes with each $U_i$ and takes $E$ to $2I-E$ by conjugation.

For the first Alice outcome Bob needs rays $y_s$ and positive weights $w_s$ satisfying
$$
 y_s^*U_iEU_j^*y_s=0\quad (i<j),\qquad
 \sum_s w_s y_sy_s^*=I_4 .
$$
For Bob outcome $s$ these equations give zero cross inner products between the three final Alice vectors, which are proportional to $\overline{\sqrt E\, U_i^*y_s}$. Alice discriminates the nonzero conditional vectors by a local projective measurement. For Alice's second outcome, $Jy_s$ with the same weights works.

The [certificate](feedback_roots.json) specifies ten rays exactly as unique real roots in rational boxes. For each root it fixes a complex component at one, gives all center coordinates in units of $10^{-12}$, and uses radius $10^{-8}$ on each of the six free real coordinates. The ten weights are uniquely defined by the completeness equation. The [verifier](check_feedback_roots.py) checks the following facts using rational arithmetic.

- The Hermitian real and imaginary parts $H_1,\ldots,H_6$ of the three $U_iEU_j^*$ are traceless and linearly independent. Hence the Hermitian matrices satisfying all six trace equations form a real space of dimension ten containing the identity.
- In each chart let $F(y)=(y^*H_a y)_a$. At the given center $y_0$ the Jacobian is invertible. With $K=F'(y_0)^{-1}$, an entrywise bound on the constant Hessians proves $\sup\|I-KF'(y)\|_\infty\le q<1$ in the box of radius $r$. Also $\|KF(y_0)\|_\infty+qr<r$. The contraction mapping theorem gives a unique root there and proves that its real Jacobian is invertible. Thus the measurements use exact rays; the rational seeds alone would only give approximate orthogonality.
- On ten specified Hermitian coordinates, the ten true outer products give an invertible matrix. The verifier bounds the perturbation from the center matrix using $4r+2r^2$ per entry. A Neumann-series bound certifies that solving for the identity on these rows gives every weight greater than $3/100$ for the unnormalized rays. The outer products form a basis of the ten-dimensional trace kernel, so equality on these rows implies the full completeness equation. This also ensures that all ten rays are distinct.

Run `python3 check_feedback_roots.py` from the problem directory. The certificate and checker have no numerical solver dependency. The search used NumPy for complex ray equations and SciPy for candidate positive weights; all ten defining boxes and their weight bounds are checked independently of that search.

## Why the protocol persists

Let $U=(U_0,U_1,U_2)$ now vary among orthogonal unitary triples near the center. Define the real linear map on Hermitian matrices
$$
 \mathcal A_U(T)=\bigl(\Re\operatorname{tr}(T U_j^*U_i),\Im\operatorname{tr}(T U_j^*U_i)\bigr)_{i<j}.
$$
At the center the six Hermitian coefficient matrices are independent: at each of the three distinct payload Pauli axes the two tag coefficients span $I,Z$. This follows because $z$ and $z^2$ have nonzero real and imaginary parts. Thus this rank stays six nearby. Let $E_U$ be the orthogonal projection of the fixed $E$ onto $\ker\mathcal A_U$ in the real Hilbert–Schmidt inner product. This projection is continuous by the full row rank formula. At the center it returns $E$. Since $I$ belongs to the kernel for every orthogonal triple, $2I-E_U$ also lies in it, and both remain positive definite nearby.

For either choice $T=E_U,2I-E_U$, the six ray equations now use $U_i T U_j^*$. The implicit function theorem continues each of the ten regular roots from that branch in its own coordinate chart. The six Hermitian coefficients remain independent and traceless, so their common trace kernel still has dimension ten and contains $I$. The chosen full-rank minor of the outer products persists (on the conjugated branch use the transported coordinates). The unique weights representing $I$ remain strictly positive by continuity. Alice therefore uses $E_U^T/2$ and $(2I-E_U)^T/2$ with branch-dependent Bob POVMs. This gives an exact protocol throughout a neighborhood. The following conservative radius makes the construction testable without a continuity assumption about a particular numerical input.

**Explicit radius.** Let $\delta=10^{-12}$. Every orthogonal unitary triple with $\max_i\|U_i-U_i^{(0)}\|_{\rm op}\le\delta$, where $U_i^{(0)}$ are the displayed center matrices, satisfies the same branch certificates with the projected effects. In the Frobenius metric the six coefficient rows of $\mathcal A_0$ are mutually orthogonal, with lengths twice the absolute real or imaginary parts of $z$ or $z^2$ (phases on the $Y$ pair can interchange them). The smallest is $14/25$. Each complex relative matrix changes by at most $2\delta$ in operator norm and $4\delta$ in Frobenius norm. Thus $\|\mathcal A_U-\mathcal A_0\|<10\delta$ and the least row singular value remains above $1/2$. Since $\|E\|_F<4$, the projection correction has Frobenius norm at most $80\delta$, using $E_U=E-\mathcal A_U^+\mathcal A_U E$ with the Moore–Penrose inverse. Both branch matrices remain positive definite: the maximum absolute row and column sums of $C$ are below $0.94$, so the original least eigenvalues exceed $0.06$.

For either branch each Hermitian ray-equation matrix changes by at most $100\delta$ in operator norm, by the triangle inequality and the original branch norm below two. Every chart vector in a certified box has Euclidean norm below three. The change in the equation vector is at most $900\delta$ in maximum norm. Each of the six real Jacobian entries per row changes by at most $600\delta$, so the induced maximum-row-sum change is at most $3600\delta$. The checker establishes $\|K\|_\infty<7$, center displacement below $10^{-10}$, and unperturbed contraction constant below $10^{-5}$ on each box. These imply
$$
 10^{-10}+7(900\delta)+(10^{-5}+7(3600\delta))10^{-8}<10^{-8}.
$$
The same boxes therefore contain simple roots for the perturbed equations. On the complementary branch conjugate by $J$ before using these bounds. Since the roots remain in the original boxes, the same matrix perturbation bound proves weight positivity and independence. The six perturbed coefficient matrices are independent as well: a linear dependence would give dependent rows of the ray Jacobian. This proves the stated radius, without claiming it is optimal.

To apply the [projective-first dimension obstruction](binary-projective-limit.md), check that this particular center is a regular point of the orthogonal-triple locus and that one-way impossibility persists there. With $W=U_1$, $V=U_2$, the real and imaginary parts of $W$ and $W^*V$ span four independent directions since their payload axes are $Z,Y$, respectively. Those of $V$ are independent since $z^2$ is neither real nor purely imaginary. Varying $W$ first and $V$ second as in the regularity proof gives rank six for the trace constraints and a 42-dimensional neighborhood after restoring the first unitary. For a first rank-one effect write its vector as $(u,v)$ in the two tag blocks. Each relative expectation, up to an overall phase, is $e^{i\alpha}u^*P u+e^{-i\alpha}v^*P v$, where the three axes $P$ are $Z,X,Y$ and $e^{i\alpha}$ equals $z$ or $z^2$. For all three complex expectations to vanish, the three Pauli expectations of each component would have to vanish, which is impossible for a nonzero pure qubit vector. Equivalently the sum of squared moduli is at least $(7/25)^2$ on every unit vector, by the same squared-modulus bound as in the [nonproduct example](coherent-exclusion.md). The center matrices are symmetric, so the reversed direction has the same obstruction. Compactness preserves strict one-way failure nearby. The closed projective-first rank-two families have dimension at most 41 in each direction, and any other nontrivial input projective measurement has a rank-one outcome. Removing those families leaves the asserted nonempty open set inside the successful neighborhood.

## Independent test of separability

A separate [exact check](check_sep_interior.py) and [atom list](sep_atoms.json) put $I/16$ in the relative interior of the cone of perfect product detectors at the center, normalized to the trace-one slice. Here the verifier uses payload-first ordering, which merely exchanges the parties' two local qubit coordinates. It checks regularity and the two exact zero amplitudes for each detector, sums 60 symmetry orbits of positive weights to $I/16$, and checks that their 960 projectors span dimension 250 (a rank witness modulo 1,000,003). This is maximal: all six real off-diagonal entries between the three target vectors vanish. A positive combination spanning this linear space lies in the interior of its trace-one convex hull relative to the 249-dimensional affine slice. This test records the margin in the separable cone; the two-message construction above establishes the operational result.
