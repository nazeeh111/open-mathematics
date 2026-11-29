# Coherent exclusion for a triple outside both structural families

**Three-effect identity.** Let $\psi_0,\psi_1,\psi_2$ be orthogonal. Suppose Bob has effects $F_l\succeq0$ summing to the identity with $(I\otimes F_l)\psi_l=0$. For the two other labels $m,n$,
$$
\langle\psi_m|(I\otimes F_l)|\psi_n\rangle
=\langle\psi_m|(I\otimes (I-F_m-F_n))|\psi_n\rangle=0.
$$
Thus it suffices to construct the three excluding effects. Bob can combine contributions to the same effect **before** he implements it. Announcing or recording a finer outcome, for example which block of a matrix contributed, can destroy orthogonality.

When Alice has support dimension two, this is an exact criterion for a one-message continuation from Bob to Alice. For sufficiency use the rank-one refinement proved in the [first-move argument](README.md#when-bob-can-finish-with-one-reply). For necessity refine a successful Bob POVM to rank one. For each original outcome the distinct labels have pairwise orthogonal conditional supports on Alice, so each finer conditional vector remains in its label's support. Three nonzero vectors cannot be mutually orthogonal in dimension two. Group the rank-one effects according to a label they exclude. This produces $F_0,F_1,F_2$. Integrating over outcomes gives the same grouping for general measurable POVMs (assign the least excluded label in a tie). Equivalently one may take positive densities with respect to the finite trace measure, then take their measurable spectral refinement. In finite dimensions the finite refinement in the sufficiency proof already implements any feasible grouped effects.

## The input

Use the first qubit as a block index and the second as a tag. The encoding matrices are $I,W,V$, where
$$
W=\begin{pmatrix}B&0\\0&-B\end{pmatrix},\qquad
V=\begin{pmatrix}0&C\\D&0\end{pmatrix},
$$
$$
 B=e^{i\pi Z/3},\quad D=e^{2\pi iZ/3},\quad
 C=e^{2\pi iH/3},\quad H=(7X+24Z)/25 .
$$
These matrices are unitary; $W,V,W^*V$ have zero trace by their block structure. Hence this is an orthogonal maximally entangled triple.

**Neither one-way direction suffices.** Replacing $C$ by $D$ gives a commuting-tag product example: $W=Z\otimes B$ and $V=X\otimes D$. The squared-modulus estimate in the [tag calculation](product-tags.md#an-irreducible-example-requiring-feedback) applies with $Z,X,Y$ as the payload axes. At that base point the Euclidean norm of the three relative expectation values on any unit vector is at least $1/2$ in either direction. Replacing the single off-diagonal block changes $V$ by $\|C-D\|=\sqrt{3/50}$, so the lower bound becomes $1/2-\sqrt{3/25}>0$. Rank-one refinement therefore rules out perfect one-way discrimination in either direction.

**No common plane.** $W$ has simple spectrum, so every invariant subspace is a coordinate subspace. $D$ is diagonal with nonzero entries, and all entries of $C$ are nonzero. Following nonzero entries of $V$ connects each coordinate to every other. There is no proper common invariant subspace.

**No common product-unitary representation.** After normalizing the identity label, arbitrary common left and right basis changes reduce to simultaneous conjugation of the relatives. If $W,V$ were conjugate to tensor products of qubit unitaries, there would be an invertible complex symmetric matrix $J$ satisfying $WJW^T=\pm J$, $VJV^T=\pm J$. Indeed every qubit gate $A$ obeys $AYA^T=(\det A)Y$ for Pauli $Y$, so a tensor gate preserves $Y\otimes Y$ up to the product of the two determinants. Transport by a common basis change gives the required symmetric form. Both four-dimensional determinants are one, hence the multipliers square to one; individual phases can be absorbed into the qubit gates.

In the ordered block and tag basis, products of two eigenvalues of $W$ equal $+1$ only at the unordered pairs $12,34$, and equal $-1$ only at $14,23$ (one-based indices). For the positive sign, $J=\operatorname{diag}(pX,qX)$. The upper block of $VJV^T$ is $qCXC^T$, whose first diagonal entry is $2q C_{11}C_{12}$. Since $J$ has zero diagonal, $q=0$ and $J$ is singular. For the negative sign $J$ has zero diagonal blocks, upper-right block $M=\bigl(\begin{smallmatrix}0&p\\q&0\end{smallmatrix}\bigr)$, and lower-left $M^T$. The diagonal entries of the upper-right block $CM^TD^T$ of $VJV^T$ are $C_{12}pD_{11}$ and $C_{21}qD_{22}$. Both must vanish, forcing $p=q=0$.

## The two messages

Let $\delta=\arg C_{11}$, where $C_{11}=-1/2+i(12\sqrt3/25)$. It follows that $\pi/2<\delta<5\pi/6$ (its imaginary part exceeds $1/(2\sqrt3)$). As in the [equatorial construction](product-protocol.md#choosing-an-equatorial-direction), choose a unit equatorial direction $t$ fixed by the Bloch rotation of $e^{-i\delta Z}C$, which has real diagonal and an equatorial rotation axis. Alice measures only her tag in the conjugate basis corresponding to $\pm t$ and sends her sign. The three states remain orthogonal: the restricted trace of $W$ vanishes because its two diagonal blocks cancel, and the two other relative matrices are off-diagonal in the untouched block qubit.

For either sign, consider the conditional **support** in each of Bob's two block coordinates. For $I,W$ the possible tag rays in each block have Bloch vectors at the input azimuth and at that azimuth minus $2\pi/3$, respectively. The minus sign on the second block of $W$ leaves its ray unchanged. For $V$ the first Bob block has the ray from $C$, displaced by $-2\delta$, and the second block has the ray from $D$, displaced by $-4\pi/3$. Negating the initial direction negates all three vectors. In both blocks the three vectors lie on the equator with every consecutive angular gap strictly below $\pi$. Their triangle contains the origin in its interior.

For block $b$ choose barycentric weights $p_{bl}$ for zero among these three unit vectors $r_{bl}$. The qubit effects $E_{bl}=p_{bl}(I-r_{bl}\cdot\sigma)$ sum to the identity and each annihilates the corresponding ray. Bob forms **three** effects $F_l=E_{0l}\oplus E_{1l}$. Each kills label $l$ and their sum is the identity on his entire system. By the three-effect identity, the surviving pair remains orthogonal after each effect. Alice's support has dimension two, so Bob can implement a finite rank-one refinement preserving this orthogonality and send its outcome as the second message. Alice then reads the correct label. This distinguishes an irreducible, non-product-unitary example from one copy without any shared ancilla. A uniform construction of such effects on suitable first branches for arbitrary triples remains missing.

Run `python3 check_tags.py` to reproduce the strict overlap bound and the two positive barycentric certificates. The checker represents each equatorial direction by its real coordinate and its imaginary coordinate divided by $\sqrt3$, allowing rational arithmetic throughout.
