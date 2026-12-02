# Three messages suffice for every imprimitive ququart triple

**Theorem.** Let $U_0,U_1,U_2$ encode three orthogonal maximally entangled pure states on $\mathbb C^4\otimes\mathbb C^4$. Normalize $U_0=I$ by a common left unitary. If the two remaining gates permute a common orthogonal decomposition into two planes, the states admit exact discrimination from one copy with at most three classical messages, starting on either side, without extra shared entanglement. The same bound holds for every triple with a nontrivial product-unitary symmetry that fixes each state ray. Consequently an unrestricted counterexample would require a primitive irreducible relative-unitary group and trivial product-unitary stabilizer modulo scalars.

This settles the two-block family left open by the [individual tag and symmetry tests](imprimitive-tags.md). It does not settle the question for arbitrary relative gates. The message bound is an upper bound; the rational example in that earlier note needs exactly two.

## Normal form and statement of the phase test

In the crossing case choose two labels with the same action on the two planes, and normalize the first to $I$. The second, $W$, preserves the blocks; the third, $V$, exchanges them. If both blocks of $W$ are traceless, take a basis in each plane with zero diagonal for its unitary block (mix its two eigenvectors with equal moduli). For each basis ray $x$, the rays $x,Wx,Vx$ are mutually orthogonal. Alice measures the conjugate basis and Bob reads the label. If the two traces are nonzero they are opposite. The determinant of a two-dimensional unitary with trace $z\ne0$ is $z/\bar z$. Thus the two block spectra are opposite. Change bases independently in the planes and rephase $W$ to obtain the first matrix below. Two further phases, one relative block-basis phase and the label phase of $V$, put both off-diagonal blocks in $SU(2)$:
$$
 W=\operatorname{diag}(B,-B),\qquad
 V=\begin{pmatrix}0&C\\D&0\end{pmatrix},\qquad
 B=\operatorname{diag}(g,\bar g),\quad g=e^{i\beta}.
$$
Order the two eigenvectors and, if necessary, replace $W$ by $-W$ and exchange them to take $0\le\beta\le\pi/2$. At either endpoint $W$ has repeated spectrum and the [one-way construction](spectral-reduction.md) applies.

Use the quaternion notation $(a,b)\mapsto\left(\begin{smallmatrix}a&b\\-\bar b&\bar a\end{smallmatrix}\right)$ and set $C=(a,b),D=(c,d)$. Assume henceforth $0<\beta<\pi/2$. Conjugating within the two blocks by diagonal determinant-one gates preserves $B$. It multiplies the entries of $C$ by independent phases, so take $a,b$ nonnegative real, choosing arbitrary phases for zero entries. The phases acquired by $c,d$ compensate in $ac$ and $b\bar d$, respectively. Put
$$
 k=|ac|,\qquad P=\Re(ac/g),\qquad
 E=P^2-k^2\cos^2\beta.
$$

| Test | First measurement | Total messages |
| --- | --- | --- |
| $E\le0$ | One of two quaternionic-line projectors, with the complementary projector as the other outcome | At most three |
| $E>0$ | Two planes chosen from the eigenbasis of $(CH)^*H^*D$ for one diagonal $H$ | At most two |

The first row has a direct finite choice of two candidate lines once the gauge below is chosen. The second row guarantees an admissible phase in the [tag protocol](imprimitive-tags.md). The construction below includes zero entries and scalar eigenaxis gates.

## The nonpositive region gives a quaternionic first measurement

Changing $D$ to $-D$ preserves the discrimination problem: conjugate by $\operatorname{diag}(I_2,iI_2)$ and rephase $V$. In either representation consider
$$
 J=\begin{pmatrix}0&Q\\Q^*&0\end{pmatrix},\qquad Q=(x,y),\qquad \|Q\|=1 .
$$
Alice measures the transposes of $(I\pm J)/2$. The overlap with $W$ vanishes. Directly taking the traces against $V$ and $W^*V$ gives the two real conditions
$$
 \Re(k_1x+l_1y)=\Re(k_2x+l_2y)=0,\quad
 k_1=a+c,\ k_2=ga-c/g,\ l_1=b-\bar d,\ l_2=g(b+\bar d).
$$
Both planes are quaternionic lines. Write $N=Q-BQB^*+CQ^*D^*$. This is the off-diagonal entry of the sum of the three conjugates of $J$. The [quaternionic branch theorem](spin-completion.md) supplies a two-message continuation on both outcomes when $\|N\|\le1$: Bob filters along a line of quaternionic effects, Alice measures a conditional qubit basis and Bob identifies the label. Reversing the sign of $J$ leaves the norm unchanged.

Let $S=a^2+|c|^2$ and $\eta=-S\sin\beta+2\Im(ac/g)$. If $S=0$ take $Q=(1,0)$: both $k_j$ vanish, $Q-BQB^*=0$, and the score equals one. Otherwise the two choices of sign of $D$ have $\eta$ values with mean $-S\sin\beta<0$. Use one with $\eta<0$, and use its signed $c,d,P$ below. Then $\Delta=k_1\bar k_2-k_2\bar k_1=2i\eta$ is nonzero. The solutions to the overlap equations are $x=my+n\bar y$, where
$$
 m\Delta=-\bar k_2 l_1+\bar k_1 l_2,\qquad
 n\Delta=-\bar k_2\bar l_1+\bar k_1\bar l_2 .
$$
Before normalizing $Q$, use the two candidates $y=1,i$. Write $M=bc m-ad\bar n-ac$. Indeed the transverse complex coordinate of $CQ^*D^*$ equals $bc x-ad\bar x-ac y-bd\bar y$, so $M$ is its coefficient of $y$. Since $Q-BQB^*=(0,(1-g^2)y)$ and $\|CQ^*D^*\|=\|Q\|$, the mean of $\|N\|^2-\|Q\|^2$ over these two candidates is $4\sin\beta\,L$, where $L=\sin\beta-\Im(M/g)$. The terms involving $\bar y^2$ cancel in this two-point average. Substitution gives
$$
 \eta L=S\cos^2\beta-2P^2+2P\Re(b\bar d)\cos\beta .
$$
For a direct verification, insert the two Cramer numerators above in $M\Delta$, then take $\eta\sin\beta+\Re(M\Delta/g)/2$. The [polynomial checker](check_imprimitive_coverage.py) verifies the identity modulo the two quaternion unit norms and $|g|=1$.

This numerator is invariant under the twist. Put $u=P/\cos\beta$. When $E\le0$, one has $|u|\le k$, so
$$
 2u^2-2u\Re(b\bar d)\le2k(k+|b\bar d|)\le2k\le S.
$$
Here $|a||c|+|b||d|\le1$ by Cauchy–Schwarz. It follows that $\eta L\ge0$ and $L\le0$. Select either candidate whose excess is nonpositive and normalize $Q$ to unit length. The conditions are homogeneous, so this gives the required projector and a perfect continuation.

## The positive region gives three tags enclosing the origin

Let $H=\operatorname{diag}(e^{i\gamma},e^{-i\gamma})$ and $z=e^{-2i\gamma}$. Write $r$ for the imaginary quaternion part of $(CH)^*H^*D$ and $s$ for its conjugate by $CH$. Thus $\|r\|=\|s\|$. In axial and transverse coordinates, putting $X=\Im(z\bar a c)$ and $Y=\Im(b\bar d)$ gives
$$
 r_z=X+Y,\quad s_z=X-Y,\qquad
 r_\perp=z\bar a d-b\bar c,\quad s_\perp=-zcb+da .
$$
These formulas also follow by multiplying the two quaternion factors in opposite orders. The three tag axes are $r$, the rotation of $r$ multiplying its transverse coordinate by $g^2$, and $s$. First suppose $Y\ne0$. On arcs with $XY<0$ and $|X|<|Y|$, their axial coordinates satisfy $r_z/s_z<0$ and $|r_z|<|s_z|$. Thus $r_\perp\ne0$, $|s_\perp|<|r_\perp|$, and
$$
 F=\frac{r_zs_\perp}{s_zr_\perp}
$$
is inside the unit disk. If $F$ lies on the chord from $1$ to $g^2$, write $F=(1-t)+t g^2$. In full three-dimensional coordinates the corresponding convex mixture of the first two axes is exactly $(r_z/s_z)s$. The negative ratio gives positive weight to the third tag and hence a convex combination equal to zero.

We show that the chord must be reached. It is the intersection of the unit disk with the line $\Re(F/g)=\cos\beta$. Put $\alpha=\arg(ac)$. At the two endpoints $z\bar a c=\pm k$, one has $X=0$ and $F=\mp e^{i\alpha}$. Indeed, writing $a=|a|e^{iA}$, $c=|c|e^{iC_0}$ and $z=\epsilon e^{i(A-C_0)}$, one obtains $r_\perp=e^{-iC_0}(\epsilon|a|d-|c|b)$ and $s_\perp=e^{iA}(|a|d-\epsilon |c|b)$. Neither vanishes since $Y\ne0$, and $r_z/s_z=-1$ there. At the endpoints the values of $\Re(F/g)$ are therefore $\pm\cos(\alpha-\beta)$. Since $E>0$, their absolute value exceeds $\cos\beta$.

Follow the semicircle of $z\bar a c$ on which $XY<0$. If $|Y|>k$, the two endpoints are linked by a continuous path of the indicated $F$ values. If $|Y|\le k$, follow each endpoint arc up to the first place where $X=-Y$. There $F=0$, as $s_z=-2Y\ne0$ and $r_\perp\ne0$ by equal lengths. The two image paths meet at zero, again joining the endpoint values. The intermediate value theorem gives $\Re(F/g)=\cos\beta$. The crossing is at an actual interior point of one of the arcs since $\cos\beta>0$ and the endpoint inequalities are strict. This proves the claimed tag condition.

When $Y=0$ both endpoint axes in the display above are equatorial if nonzero. Since $E>0$, both $a$ and $c$ are nonzero, and $\cos^2(\alpha-\beta)>\cos^2\beta$. Equivalently $\alpha$ modulo $\pi$ lies strictly between $0$ and $2\beta$. Choose the sign $\epsilon$ so $\epsilon e^{i\alpha}$ lies on the short arc from $-1$ to $-g^2$. Take $z=\epsilon e^{i(A-C_0)}$. If $r\ne0$, the endpoint formulas give $s_\perp/r_\perp=\epsilon e^{i\alpha}$. Thus the third axis is opposite a positive combination of the first two.

If $r=0$ at this chosen endpoint, the eigenaxis gate is scalar. Write $CH=(A',B')$, where $A'\ne0$. Use a unit equatorial axis with transverse coordinate $w=B'\overline{A'}/|A'B'|$ if $B'\ne0$, or any $|w|=1$ otherwise. Its conjugate by $CH$ is again equatorial. Indeed the new axial term vanishes because $A'w\overline{B'}$ is real, and the transverse coordinate is $(A')^2w+(B')^2\bar w=e^{2i\arg A'}w$. Since $e^{2i\arg A'}=\epsilon e^{i\alpha}$, this gives the same enclosing triple. In this scalar case the selected axis replaces $r$ in the measurement prescription.

Take $u_0$ on the selected eigenaxis of $(CH)^*H^*D$. Alice's first plane is spanned by $|0,u_0\rangle,|1,Hu_0\rangle$ in transposed encoding coordinates, with its orthogonal complement as the second outcome. After Bob undoes $H$ on the bottom block, the hypotheses have three orthogonal Bell payloads and the three local qubit tags just constructed. The other outcome negates their Bloch directions. Bob uses the weighted complementary tag projectors to exclude a label and measures his payload for the surviving pair before replying. Alice reads the label. The [explicit tag construction](imprimitive-tags.md) gives the details and the degree-six phase test. The sign brackets above also specify a phase directly by continuity.

## Degeneracies, round scope and symmetry

The endpoint and scalar-gate rules above give finite instruments even at degeneracies. In the quaternionic case Bob uses a binary filter, Alice a binary measurement and Bob a local readout. In the tag case Bob uses at most three exclusion outcomes and a binary payload measurement and Alice a local readout. For algebraic encodings the sign tests, the cubic in the quaternionic branch theorem and the phase equation in the tag construction provide algebraic specifications of the measurements; alternatively one can use the [finite real polynomial test](qubit-continuation.md) for a binary projective first measurement and two further messages. The adjoints of the encodings have the same block form, so either party can start. All branches terminate within the stated bound. No infinite-round limit or unattained supremum is involved.

If every gate preserves both blocks, the [reducible theorem](common-plane.md) already applies. For an irreducible relative group, an orthogonal system of imprimitivity has equally sized blocks: otherwise the sum of an orbit of blocks is a proper common reducing space. In dimension four, a nontrivial system consists of two planes or of four lines. Even if a system is initially given as an algebraic direct sum, its coordinate projections $P_j$ are permuted under unitary conjugation. The positive $\sum_j P_j^*P_j$ commutes with the irreducible group and is scalar; the inner product of vectors in different summands therefore vanishes. The four-line case gives [jointly monomial encodings](monomial.md). This proves the imprimitive assertion in full.

For the symmetry assertion, after normalizing the first gate to $I$, a non-scalar product unitary fixing its ray has the form $\bar S\otimes S$ up to phase. Fixing the other rays says $S U_j S^{-1}=\lambda_j U_j$ with $\lambda_j^4=1$ by determinants. For an irreducible triple not all phases can be one, by Schur's lemma. If either phase is $\pm i$, replace $S$ by $S^2$; otherwise retain it. The resulting phases are signs, at least one negative. Squaring once more commutes with the relative gates, so that square is scalar. Rephase the resulting unitary to an involution. An odd gate exchanges its two eigenspaces, forcing both to have dimension two. This supplies precisely the two-plane system treated above. A primitive triple can still be distinguishable; primitivity and absence of pointwise local unitary symmetry are necessary conditions on any counterexample.

For an irreducible pair, the pointwise-symmetry part is directly testable from the input matrices. For each of the three nontrivial sign pairs $(e,f)$ solve the complex linear equations $TW=eWT$, $TV=fVT$ in the sixteen entries of $T$. A nonzero solution has $T^*T$ commuting with both unitaries, hence $T^*T$ is a positive scalar times identity. Normalize $T$ to a unitary and then rephase it to an involution as above. Conversely the argument by squaring shows that some such sign pair is detected whenever a nontrivial pointwise symmetry exists. This supplies the block decomposition even if it was absent from the input description.

There is room for primitive counterexample candidates. Among normalized pairs $(W,V)$ on the [regular simple irreducible locus](spectral-reduction.md), the input dimension is 26 over the reals. A crossing pair with a two-plane system has at most 24 parameters: eight for the common plane and at most eight for each block-preserving or block-exchanging unitary, even before imposing orthogonality. Four permuted lines give at most 20 parameters, twelve for the orthogonal lines and eight for the two sets of entry phases. Label and block permutations introduce only finitely many choices. These semialgebraic dimension bounds preclude extending the imprimitive result to all inputs by density.

## Verification and contribution

Run `python3 check_imprimitive_coverage.py` from this folder for the exact mean identity. The [Lean algebra certificate](lean/ImprimitiveAverage.lean) checks the Cramer identities, the mean for complex unit-norm gate coefficients, and the twist choice giving a nonpositive mean in the first region. The [Lean phase certificate](lean/ImprimitiveCoverage.lean) checks the scalar inequalities, the disk-chord parameterization and the intermediate-value crossing lemma. From a Lean and mathlib 4.19.0 environment run `lake env lean /absolute/path/to/file.lean` for each file. Quantum interpretations, the scalar-eigenaxis construction, and the group reduction are proved above. Nazeeh Abdul-Hadi specified the unrestricted one-copy discrimination problem, resource model, and verification requirements. OpenAI Codex derived and drafted this partial classification and used independent agent review, exact polynomial arithmetic and Lean 4. The quantifier over primitive irreducible ququart triples remains unresolved.
