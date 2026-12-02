# What a candidate isometry must do on one and two trits

Fix the eight-dimensional binary code and the [rank-five isometry equations](binary-symmetries.md#an-exact-construction-problem-at-rank-five). These conclusions apply to any complex isometry $V$ solving those equations. Use the transposed logical Pauli representation on the input of $V$, as required by the Choi contraction in the residual equations. In standard logical Pauli coordinates transpose changes only a sign; in other coordinates the whole representation and its eigenbases are conjugated. The label counts do not depend on this choice.

For a trit operator $Q$ on sites $T$, expand $V^\dagger Q V$ in the 64 logical Paulis. If $Q$ is traceless, the coefficient at $L$ vanishes whenever $L$ has a physical binary representative on some four-set containing $T$. This is exactly the joint Weyl constraint (transposing a logical Pauli changes at most its sign in Pauli coordinates). The [enumeration](five_channels.py) leaves respectively 0, 3, 32 and 56 possible labels for $|T|=1,2,3,4$. These counts hold on each individual support.

**One erased trit.** Compression of every single-site observable is scalar, with scalar given by the maximally mixed trit expectation. Thus the logical reference is independent of that trit. The other seven trits have 24 equal nonzero eigenvalues when the input to $V$ is maximally mixed: purify by the eight-dimensional reference and use the complementary Schmidt spectrum.

**Two erased trits.** The three surviving Paulis anticommute in pairs, and their labels multiply within the same four-element group after including the identity. They generate a single logical qubit matrix algebra. To see the factorization directly, a pair of generators can be brought to $Z\otimes I_4$ and $X\otimes I_4$; the third is proportional to their product. Consequently the output on the two trits depends only on one logical qubit, with the logical factorization allowed to vary with the pair. In that factorization the pair channel equals a channel $\Lambda$ on the one logical qubit after tracing out the other four dimensions: the compression of every observable acts as identity on that factor. The channel maps $I_2/2$ to $I_9/9$. Positivity now gives
$$
\rho_{T}\preceq 2 I_9/9
$$
for the image of **any** logical density matrix, since every qubit input is bounded by $I_2$. In particular every pure ternary stabilizer state in the range of $V$ would be two-uniform: its two-site reduction is proportional to a projector of rank 1, 3 or 9, and this bound forces 9.

## Odd-dimensional cuts exclude specific stabilizer images

For seven balanced cut pairs, the logical operators represented on one side form a maximal abelian subgroup $H$ of size eight (the complementary side yields the same subgroup). For any one of its eight joint eigenvectors $b$, the projector $|b\rangle\langle b|$ is a linear combination of this subgroup. The residual equations then give every traceless trit Weyl on that side zero expectation in $Vb$. Thus the eight orthonormal images are each maximally entangled across that ternary $81$-by-$81$ cut.

Here is a quantitative test independent of stabilizer theory. Write the flattenings of two orthogonal maximally entangled vectors on an odd $d$-by-$d$ cut as $U/\sqrt d,V_0/\sqrt d$. A unit superposition with squared weights $p,1-p$, both nonzero, has maximal squared Schmidt coefficient at most $(1+2\sqrt{p(1-p)})/d$. Its purity is at least
$$
\frac1d+\frac{4p(1-p)}{d^2}.
$$
Absorb the relative phase into a unitary $W$ proportional to $UV_0^\dagger$, which has zero trace by orthogonality. For eigenphases $\theta_j$ of $W$, the reduced eigenvalues are $(1+2\sqrt{p(1-p)}\cos\theta_j)/d$. Both the cosines and the sines sum to zero. Choose a sign for each sine, choosing either at zero. The sum of the signs is an odd integer, so
$$
1\le \left|\sum_j\operatorname{sign}(\sin\theta_j)\right|
\le\sum_j(1-|\sin\theta_j|)\le\sum_j\cos^2\theta_j.
$$
Squaring and summing the reduced eigenvalues gives the claimed bound.

In particular no strict two-term superposition of the eight images for $H$ can be a ternary stabilizer state. Its marginal fails exact flatness by the purity bound; a deficient stabilizer marginal has largest eigenvalue at least $3/81$, while the two-term bound is at most $2/81$.

Of the 135 logical stabilizer bases, 50 have a four-element intersection between their unsigned stabilizer and at least one of the seven groups $H$. Each such basis ray has exactly two nonzero coefficients in the eigenbasis of that $H$: the two shared independent signs leave two possibilities, and a nonshared commuting-basis generator exchanges those possibilities. Thus **400 distinct logical stabilizer rays must have nonstabilizer ternary images** in every solution of the rank-five equations. The set of rays is counted without stabilizer phase conventions because each logical stabilizer ray determines its own maximal commuting Pauli subgroup.

The one-site scalar compression gives exact recovery from any one erased trit. For two erased trits the other four-dimensional logical factor can be recovered exactly from the remaining six trits. Explicitly, for each basis symbol $j$ of the erased pair write $E_j=(\langle j|\otimes I)V$. The compression property gives $E_j^\dagger E_k=M_{jk}\otimes I_4$. In a product logical basis $|u,v\rangle$ the vectors $E_j|u,v\rangle$ therefore have Gram entries $(M_{jk})_{uu'}\delta_{vv'}$. An isometry on their span sends them to $|e_{ju}\rangle\otimes|v\rangle$ by equality of Gram matrices. Tracing out the auxiliary factor recovers the logical four-dimensional subsystem, including its correlations with a reference. The subsystem can depend on which pair was erased.

[Lean check of the odd-spectrum numerical inequalities](lean/OddSpectrum.lean). The channel and spectral reductions from the isometry equations are given above.

## Four-term bins with stabilizer columns

If the chosen logical stabilizer basis meets an abelian cut subgroup $H$ in just one independent sign, the change to the $H$ eigenbasis mixes four columns at a time. A joint-sign bin has dimension four. Within it the two remaining commuting generators of $H$ act transitively by translations of $\mathbb F_2^2$ on the four labels. Choose their commuting involutive lifts and apply them to one basis ray to fix the phases of the other three. Their joint eigenvectors are then exactly the Walsh combinations, up to phases and reordering. No general four-by-four complex Hadamard assumption is needed.

If all four input ternary columns in such a bin are stabilizer states, they must each already be maximally entangled on this cut. To prove this, let $A_b$ be the four input flattenings multiplied by nine, $b\in\mathbb F_2^2$, absorbing the basis phases. The four matrices $\frac12\sum_b(-1)^{k\cdot b}A_b$ are unitaries. Hence $\sum_b A_b A_b^\dagger=4I=\sum_b A_b^\dagger A_b$. Each $A_b$ is either unitary or a rank-27 partial isometry scaled by $\sqrt3$, by the stabilizer marginal spectrum and $A_b A_b^\dagger\preceq4I$. Any nontrivial supported stabilizer Weyl must occur in exactly three of the four columns (their expectations sum to zero). Since each deficient column supports one projective Weyl line at most, a bin with a defect has exactly three deficient columns. On each side their three rank-27 projections sum to the identity and hence have orthogonal ranges.

Write $A_f$ for the one full matrix in such a bin. For a deficient $A_b$, Fourier inversion on the four row Gram equations at displacement $b-f$ gives $A_f A_b^\dagger + A_b A_f^\dagger=0$: the two other terms vanish because the other two deficient columns have disjoint right supports. The skew-Hermitian matrix $A_f A_b^\dagger$ has trace zero by column orthogonality. But it has precisely 27 nonzero singular values, all $\sqrt3$. Its nonzero eigenvalues must be $\pm i\sqrt3$ and cannot sum to zero in odd number. This excludes the defect.
