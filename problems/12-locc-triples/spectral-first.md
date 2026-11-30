# A sharp test for starting in a relative unitary’s invariant plane

Normalize the labels to $I,W,V$. Suppose Alice starts with the projectors $P^T,(I-P)^T$, where $P$ is a rank-two orthogonal projection commuting with $W$. Assume this measurement preserves the pairwise orthogonalities. A perfect continuation exists if and only if $V$ exchanges the two input planes. When it exists, one Bob reply suffices. Otherwise every continuation, even by separable measurements and their limits, has a positive error.

On the $P$ branch write $S=\operatorname{ran}P$. The first two conditional states are maximally entangled on the same two-qubit space $\bar S\otimes S$, since $W$ preserves $S$. The third has probability mass
$$
 L=\tfrac12\|PVP\|_F^2
$$
in that space. In these formulas $\bar S$ is Alice's physical support. The following trace estimate proves a lower bound of $L/9$ on the equal-prior conditional error.

## A saturated two-qubit subspace

Let $\Pi$ project onto a local two-by-two subspace containing two normalized maximally entangled states of the conditional ensemble. Let $\psi$ be its third normalized state. For any separable three-label POVM $M_0,M_1,M_2$, write $e_i$ for its error probability on label $i$. The compression of each effect by $\Pi$ is separable on the two-qubit space. For either of the first two states the expectation of a compressed effect is at most half its trace. This follows for each positive rank-one product summand from the two equal Schmidt coefficients, and then by summation. Hence
$$
 t=\operatorname{tr}(\Pi M_2\Pi)\le 4-2(1-e_0)-2(1-e_1)=2(e_0+e_1).
$$
Now $\|\Pi M_2^{1/2}\|_{\rm op}^2\le t$ and $\|(I-M_2)\psi\|^2\le e_2$ because $0\le M_2\le I$. Splitting $\psi=M_2\psi+(I-M_2)\psi$ gives
$$
 \|\Pi\psi\|\le\sqrt{t}+\sqrt{e_2}\le\sqrt{3(e_0+e_1+e_2)}.
$$
Thus the mean error is at least $\|\Pi\psi\|^2/9$. The bound applies to every separable continuation and hence to arbitrary rounds, also when success probabilities are taken in the limit.

## Completing the protocol

The two branches each have probability one half on every label. For a unitary on two equal-dimensional blocks, $\|PVP\|_F^2=\|(I-P)V(I-P)\|_F^2$. Indeed the squared Frobenius norms in either block row or block column sum to two, and subtracting the common cross block gives this identity. Both branches therefore have the same lower bound $L/9$.

If $L=0$, both diagonal blocks vanish and $V$ exchanges $S,S^\perp$. On the $P$ branch Bob's support identifies the third label by lying in $S^\perp$. On $S$, $W|_S$ is a traceless two-dimensional unitary by the assumed first-step orthogonality. Bob measures in an equal-weight basis of its two eigenvectors. Each outcome leaves Alice with orthogonal vectors for the first two labels. Bob can combine the support test and the basis measurement in one local measurement and send its outcome. The complementary branch works with $S,S^\perp$ interchanged. Alice receives the label using two messages in total.

This test explains why a protocol that starts in a relative eigenplane can fail even if later rounds are unlimited. Every commuting projection for a simple relative spectrum is a sum of its eigenline projections. The argument places no bound on a different first measurement.
