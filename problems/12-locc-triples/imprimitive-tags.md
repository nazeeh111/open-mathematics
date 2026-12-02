# Two messages by aligning the local qubit tags

Consider the imprimitive ququart encodings $U_0=I$, $U_1=\operatorname{diag}(B,-B)$ and $U_2=\left(\begin{smallmatrix}0&C\\D&0\end{smallmatrix}\right)$, with $B=e^{i\beta Z}$ and $C,D\in SU(2)$. For
$$
 B=(3+4\mathbf i)/5,\quad C=(-2+\mathbf i+2\mathbf k)/3,\quad
 D=(2\mathbf i-\mathbf j+2\mathbf k)/3
$$
in the [quaternion coordinates](imprimitive-graph.md), the minimum classical message count is **two**. Either party can start. Every strategy starting on a quaternionic line of any shared gate-compatible Kramers symmetry has a positive error gap on this input, even allowing an unrestricted LOCC continuation. The protocol below starts with a different two-plane. Its strict tests also apply on a relatively open neighborhood within the imprimitive family.

## A first measurement with explicit directions

Let $R_G$ denote the rotation of qubit Bloch vectors by $G$. Take $x=(1,2,0)/\sqrt5$ and $y=(-2,1,0)/\sqrt5$ in standard Pauli order $X,Y,Z$. Alice uses the transposed projector onto the span of the top-block ray with Bloch vector $x$ and the bottom-block ray with Bloch vector $y$, or its complement. This preserves orthogonality: the even labels have cross overlap proportional to the difference of the expectations of $B$ at $x$ and $y$, which vanishes at equal latitude. The odd label is already orthogonal by block parity.

On the first outcome the top-block tags for the three labels have directions $x,R_B x,R_C y$; the bottom-block tags have directions $y,R_B y,R_D x$. The exact identities
$$
 39x+25R_Bx+40R_Cy=0,\qquad 7y+25R_By+24R_Dx=0
$$
give positive weights summing to one on each block after division by 104 and 56, respectively. Bob makes a three-outcome measurement. In each block his effect for label $i$ is twice its weight times the projector orthogonal to that label's tag in that block. The two block sums are each identity. Bob uses **one block-diagonal square root per outcome**, keeping the block coherence. The indicated label is eliminated in both blocks. Outcomes excluding either even label preserve the orthogonality of the surviving pair because their block parities differ. On the outcome excluding the odd label, the even-pair overlap is also zero: the other two effects annihilate one of this pair, their sum with the third effect is identity, and the original overlap is zero. For the complementary first projector all Bloch vectors negate and the same weights work.

Bob can start the standard one-way measurement for the surviving orthogonal pair before sending his reply. He chooses a local basis making the conditional Alice vectors pairwise orthogonal (the zero-diagonal construction for the traceless pair overlap), measures, and sends both outcomes to Alice for the final label. Thus Alice's first message and Bob's reply suffice. This construction works for *any* equal-latitude pair $x,y$ for which both displayed triples of directions enclose the origin, with their own weights. [Walgate et al., discrimination of two orthogonal pure states](https://arxiv.org/abs/quant-ph/0007098)

## A phase construction working in either direction

Choose a diagonal $H=e^{i\gamma Z}$ and a unit eigenvector $u$ of $M=(CH)^*H^*D$. Take the two orthogonal first-measurement planes
$$
 P_u=\operatorname{span}\{|0\rangle\otimes u,\ |1\rangle\otimes Hu\},
 \qquad P_{u^\perp}=P_u^\perp .
$$
Alice measures their transposes in the encoding coordinates and sends the outcome. Use the indicated two spanning vectors as the input coordinates on the retained qubit. Bob applies the block-diagonal unitary $\operatorname{diag}(I,H^*)$. Then the first two inputs factor as the even Bell states $\Phi^+,\Phi^-$ on the retained qubit and Bob's block qubit, with Bob's local tags $u,Bu$, respectively; $H$ commutes with $B$. On the third input the two tag vectors are $H^*Du$ and $CHu$. They are proportional by the eigenvector condition. Thus the third payload is an odd maximally entangled qubit state and its tag is $CHu$. The three payloads are mutually orthogonal. A common diagonal basis conjugation and an individual state phase put the odd payload in the standard $X$ form while preserving the even payloads. The other first outcome has exactly the antipodal tag Bloch vectors because $u^\perp$ is the other eigenline and the same three tag gates are unitary.

Let $r_0,r_1,r_2$ be the three tag Bloch vectors. If $\sum_i p_i r_i=0$ for $p_i\ge0$, $\sum_i p_i=1$, Bob uses the tag POVM $2p_i|t_i^\perp\rangle\langle t_i^\perp|$ with $t_i$ the corresponding tag. An outcome excludes label $i$. Bob measures his payload in a basis that allows Alice to distinguish the remaining two Bell states and sends both outcomes in a single reply. Alice reads the label. The same weights work on the complementary first outcome. The [Bell-tag theorem](bell-tags.md) also proves necessity of the triangle condition for a perfect continuation of this fixed split, including in the LOCC closure. This test covers preparation on a single copy with no other shared entanglement.

## Exact phase and weights

Use $H_{11}=(1+it)/(1-it)$, where the sign of $H$ is immaterial. Write $M=m_0I+i n\cdot\sigma$ in Pauli coordinates. If $n\ne0$, an eigenline has Bloch direction $n/\|n\|$. Let $L(t)$ be the three-column matrix formed by the rotations of $n$ by $I,B,CH$. Three positive weights exist if $\det L=0$ and the cross product of two rows has three same-sign nonzero coordinates. The row test ensures rank two and excludes $n=0$.

| Initiating direction | Rational interval for $t$ | Lower bound on each normalized weight |
| --- | --- | --- |
| Alice first | $[-0.30148590,-0.30148588]$ | $0.27120$ |
| Bob first | $[-0.26811462,-0.26811460]$ | $0.22136$ |

The [interval checker](check_imprimitive_tags.py) gives opposite determinant signs at the endpoints and positive cofactors, up to an overall sign, throughout each bracket. An exact phase exists by continuity, and the normalized cofactors at a zero give the protocol's probabilities. Reversing the direction uses the adjoint encodings (equivalently transpose and conjugate all local descriptions), whose blocks are $B^*,D^*,C^*$. The strict bracket and weight conditions persist for nearby imprimitive blocks.

For a general imprimitive input the nonscalar phase search has a simple degree bound. Write $H=e^{\mathbf i\gamma}$, $C=a+b\mathbf j$, $D=c+d\mathbf j$ and $z=e^{-2i\gamma}$, with $a,b,c,d$ complex. In quaternion imaginary coordinates (coefficient of $\mathbf i$, complex coefficient of $\mathbf j$), the unnormalized first and third directions are
$$
 r=(\Im(z\bar a c+b\bar d),\ z\bar a d-b\bar c),\qquad
 s=(\Im(z\bar a c+d\bar b),\ -zcb+da).
$$
Indeed, with $X=H^*C^*$ and $Y=H^*D$, they are the imaginary parts of $XY$ and $YX$, respectively, since conjugation by $CH=X^{-1}$ interchanges the products. The middle column is a fixed rotation of $r$ by $B$. Thus every real entry of the three columns has Laurent exponents in $\{-1,0,1\}$ on the unit circle and the determinant has exponents from $-3$ to $3$. Unless identically zero it gives at most six candidate phases modulo the sign of $H$. At a nonscalar candidate check the convex hull directly, allowing zero weights. If $M$ is scalar its eigenaxis is free and must be tested separately. For algebraic inputs, including an identically zero determinant, the phase, unit axis and simplex conditions are a finite real polynomial feasibility problem. The [coverage theorem](imprimitive-coverage.md) proves that the tag protocol together with the two shared-symmetry tests covers the whole imprimitive family.

## Lower bound and shared symmetries

Write $J=\operatorname{diag}(I_2,-I_2)$ and $\Theta=(I_2\otimes iY)\mathcal K$, where $\mathcal K$ is ordinary conjugation. Both $\Theta$ and $J\Theta$ square to $-I$ and preserve the three gates up to phases. In fact they exhaust the shared gate-compatible antiunitaries up to scalar on this example. If $A$ is another one, $S=A\Theta^{-1}$ is unitary and conjugates each normalized gate to a phase multiple. Both $\operatorname{tr}(U_1^2)$ and $\operatorname{tr}(U_2^2)=2\operatorname{tr}(CD)$ are nonzero, so the phases are signs. The four eigenvalues of $U_1$ are distinct. For the positive sign on $U_1$, $S$ is diagonal; the nonzero entries of $C,D$ force it to be scalar on each block, with equal or opposite signs between blocks. For the negative sign, $S$ exchanges corresponding top and bottom eigenlines, and its two off-diagonal blocks are diagonal unitaries. Conjugating $U_2$ to $\pm U_2$ would then require $|C_{11}|=|D_{11}|$, whereas the squared moduli are $5/9$ and $4/9$. The nonzero entries also show that the original triple has no nontrivial common reducing space. These strict nondegeneracies persist within the imprimitive family.

For each symmetry and each initiating direction the checker verifies that every orthogonality-preserving quaternionic line has squared support-sum parameter strictly above $5/4$, where the success threshold is one. It uses the real two-dimensional kernel and the rational restricted quadratic form of the [spin branch test](spin-branch.md). Passing from $\Theta$ to $J\Theta$ amounts to changing $D$ to $-D$ in these coordinates: conjugate the gates by $\operatorname{diag}(I,iI)$ and rephase the odd gate. The same strict bounds hold in a relative neighborhood by continuity and full row rank of the three constraints.

Any trace-one preserving effect supported on such a line must be half its projector, by the three independent qubit overlap constraints on the supercritical side of that test. Its branch then fails even the PPT bound. A nonpreserving effect leaves a nonorthogonal pair. The compact set of trace-one effects supported on lines for either symmetry and compactness of separable readouts give a positive uniform error gap for starts restricted in this way. A hollow ray would lie on a preserving $\Theta$-line and would itself be a preserving rank-one effect there. This rules out one message in both directions, including a sequence of one-message protocols with errors tending to zero. The restriction on symmetry concerns a common antiunitary intertwining the original gates up to phases. Other two-planes can have different quaternionic structure after projection.

## Limits of the phase construction

The triangle protocol alone need not find a split. For example, take $C=I$, $D=e^{i\delta Z}$ and $0<2\beta<\delta<\pi$. For nonscalar $M$ the tag eigenaxes are polar and all tags agree. When $M$ is scalar, all gates rotate about the same pole, so an enclosing triangle requires an equatorial input. Its three azimuths, up to common rotation and reversal, are $(0,2\beta,\delta)$ or $(0,2\beta,\delta+\pi)$. Both triples of azimuths lie in an open semicircle. Reversing the parties negates these angle sets up to rotation. The feasible parameter set is closed by compactness of $H$, the eigenray and the probability simplex, so this failure also holds on nearby irreducible imprimitive inputs. Other protocols remain available.

Run `python3 check_imprimitive_tags.py` from this folder. The two exact phase brackets, the weight inequalities and the four symmetry obstructions use standard-library rational arithmetic. The [four-effect perturbation argument](spin-continuation/README.md#four-rank-two-first-outcomes-under-general-complex-perturbations) gives three-message procedures near two other inputs. The [Lean tag certificate](lean/ImprimitiveTags.lean) verifies the rational rotations, weight normalization, zero centroids and the linear completeness identity for the explicit equatorial instrument. The [Lean norm file](lean/GraphNorm.lean) concerns the scalar step in the separate [graph-effect criterion](imprimitive-norm.md). The passage from the quaternion gates to Bloch rotations is checked in Python. The operational protocol and message lower bound are mathematical proofs. To replay the two Lean files, use Lean and mathlib 4.19.0 and run `lake env lean /absolute/path/to/file.lean` for each file. Nazeeh Abdul-Hadi specified the discrimination question, the one-copy resource model, and the verification requirements. OpenAI Codex developed and drafted these partial results, searched numerically with NumPy and SciPy, and used independent agent review, exact Python checks and Lean 4.
