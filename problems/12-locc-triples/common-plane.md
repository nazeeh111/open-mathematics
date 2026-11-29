# A perfect protocol when the relative unitaries share a plane

**Theorem.** Represent the three candidate states by their unitaries as in the [entry 12 argument](README.md). If $U_0^*U_1$ and $U_0^*U_2$ have a common invariant complex two-plane, one copy suffices for perfect discrimination with at most two classical messages and no ancillary shared entanglement.

Bob can multiply all labels by $U_0^*$, and the orthogonal complement of the common plane is invariant under each resulting unitary. Choose the corresponding common basis, with the conjugate change of basis on Alice. Write $U_j=A_j\oplus B_j$ with two-by-two unitary blocks. Join labels $j,k$ by an edge if $\operatorname{tr}(A_j^*A_k)\ne 0$. Global orthogonality says $\operatorname{tr}(B_j^*B_k)=-\operatorname{tr}(A_j^*A_k)$.

For a unit qubit vector $u$, let $s$ denote its unit Bloch vector, so $u^*(aI+i b\cdot\sigma)u=a+i b\cdot s$. Every special-unitary qubit gate has this form for real $a,b$ with $a^2+\|b\|^2=1$. Every unit Bloch vector occurs. We use the following one-way measurement. Given unit vectors $u,v$ in the two blocks, form the orthonormal basis
$$
(u,\pm v)/\sqrt{2},\qquad(u^\perp,\pm v^\perp)/\sqrt{2}.
$$
Alice measures its conjugate basis. For outcome indexed by $x$, Bob receives $U_jx$. Their pairwise inner products are the averages of the two block expectations, independent of the mixing sign. Replacing $u,v$ by their orthogonal partners negates both Bloch vectors.

### Connected overlap graph

Write $A_j=e^{i\alpha_j}S_j$ and $B_j=e^{i\beta_j}T_j$ with $S_j,T_j\in SU(2)$. Since traces of special-unitary qubit gates are real, on every edge $\beta_k-\alpha_k=\beta_j-\alpha_j\pmod\pi$. By connectivity this difference is constant modulo $\pi$. Absorb signs into the $T_j$, strip each label's global phase and remove a common block phase. Both blocks are now special unitary. For the three unordered pairs write their relative matrices as $aI+i c\cdot\sigma$ and $-aI+i d\cdot\sigma$. Put the rows $c^T,d^T$ in real matrices $C,D$ of size three. Each pair of rows has equal norm, hence $\|C\|_F=\|D\|_F$.

There are unit real vectors $s,t$ with $Cs+Dt=0$. If both matrices are singular, choose unit null vectors independently. Otherwise exchange them if needed so $D$ is invertible, and set $T=-D^{-1}C$. If $\|Ts\|$ never equals one on the connected unit sphere, it is either everywhere smaller or everywhere larger. By compactness all singular values are then strictly below one in the former case, or strictly above one in the latter. Taking the trace in $CC^T=DTT^TD^T$ contradicts the equality of squared Frobenius norms. Thus one may set $t=Ts$ for a unit solution $s$. This also gives a construction by interpolating between right singular vectors of $T$ at the two extreme singular values.

Take $u,v$ with these Bloch vectors. The real parts of each pair of block expectations sum to zero, as do the imaginary parts for either antipodal choice. Bob can distinguish the three orthogonal outputs for every Alice outcome.

### One edge

Renumber so the isolated label is 0 and multiply by its inverse on the left, making $U_0=I$. The four blocks of labels 1 and 2 are traceless, hence phases times $a_j\cdot\sigma,b_j\cdot\sigma$ for real unit axes. Write $\eta_A,\eta_B$ for the two relative phases in the pair $(1,2)$. Since this is an edge, global orthogonality gives
$$
\eta_A(a_1\cdot a_2)+\eta_B(b_1\cdot b_2)=0.
$$
Both dot products are real and nonzero, so $\eta_B/\eta_A=\pm1$ and the cross products have equal lengths. Choose $s$ perpendicular to both $a_j$ and $t$ perpendicular to both $b_j$. For positive cross-product length choose their signs to cancel $\eta_A(a_1\times a_2)\cdot s+\eta_B(b_1\times b_2)\cdot t$. At zero length any such choices work. By the Pauli product identity these choices make the pair $(1,2)$ orthogonal on every basis outcome. Perpendicularity gives the two pairs involving 0. This again takes one message.

### No edges

Normalize label 0 to the identity. In each block labels 1 and 2 are phases times perpendicular Pauli axes, since all three block traces vanish. Independent block conjugations rotate those ordered axes to $X,Z$. Up to label phases the triple is
$$
U_j=\operatorname{diag}(1,z_j)\otimes P_j,\qquad (P_0,P_1,P_2)=(I,X,Z),\quad z_0=1 .
$$
This is the dimension-four case of Nathanson's two-way construction. Here are explicit effects that include collinear and coincident phases. [Nathanson, Appendix A.1](https://arxiv.org/pdf/1310.4220)

Conjugating all unitaries by a Pauli controlled on the second block flips either, both, or neither of $z_1,z_2$, since Pauli conjugations implement the four sign choices on $X,Z$. This conjugation requires only preset local unitaries. The three complex numbers $1,z_1,z_2$, viewed as real two-vectors, are linearly dependent. Choose a nonzero real dependence, multiply it by a common sign if needed to make the first coefficient nonnegative, and flip the two allowed phases so the other coefficients become nonnegative. Normalize to get weights $p_j\ge0$ with $\sum p_j=1$ and $\sum p_jz_j=0$, using the resulting signed phases.

Alice measures her block qubit in the plus/minus basis and sends sign $h$. Bob's block qubit becomes $(1,hz_j)/\sqrt2$, while the labeled Bell pair on the other qubits is intact. Bob uses effects $2p_j|b_j\rangle\langle b_j|$ with $b_j=(1,-hz_j)/\sqrt2$. The centroid identity makes the effects sum to the identity. Outcome $j$ rules out label $j$, including the harmless case of an effect of weight zero. For the two surviving Bell labels Bob can measure first on the intact pair. Indeed, for either ordering of the parties, the relative qubit unitary of two orthogonal Bell states is traceless, so a basis perpendicular to its Pauli axis gives two orthogonal conditional states to the other party. Bob sends the excluded label and his Bell-qubit outcome together. Alice then reads the correct label with certainty.

All cases use finite measurements. Run `python3 check_blocks.py` for rational examples checking the first two basis constructions and the interior and boundary exclusion measurements. The [tag-qubit argument](product-tags.md) treats an irreducible example, illustrating why a protocol for a common plane leaves the unrestricted problem open.
