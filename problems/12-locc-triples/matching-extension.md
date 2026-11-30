# Extending a fixed matching test

Let $\pi=(12)(34)$ and let $W$ be any phased permutation with $W|a\rangle=\omega_a|\pi(a)\rangle$, where $|\omega_a|=1$. Let $D=\operatorname{diag}(d_1,d_2,d_3,d_4)$ with $|d_a|=1$ and $\operatorname{tr}D=0$, and put $V=WD$. Use the encodings $I,W,V$ for the three maximally entangled states. They are Hilbert–Schmidt orthogonal because $W,V$ have zero diagonal and $W^*V=D$. The [binary test](binary-label.md) accepts the identity label with the fixed projector
$$
M_0=\sum_{a=1}^4 |a,a\rangle\langle a,a|.
$$

**Classification.** A perfect separable three-label measurement with this fixed label-zero effect exists if and only if some $d_a$ in the first cycle is antipodal to some $d_b$ in the second cycle. In the affirmative case two classical messages suffice. In the other case even separable POVMs with the fixed effect have an equal-prior success maximum strictly below one.

## Exact success probability with the prescribed effect

For equal input priors, let $D_*=\max_{a\in\{1,2\},\,b\in\{3,4\}} |d_a-d_b|$. The optimal success probability subject to the fixed label-zero effect is
$$
 P_{\rm succ}^{\rm SEP,\,fixed}=\frac23+\frac{D_*}{6}.
$$
A finite two-message LOCC protocol attains it. In particular this also gives the optimum over arbitrarily many LOCC rounds and over limiting protocols with this effect.

To prove the upper bound, refine the two rejecting effects into rank-one product terms, absorbing their weights into the vectors. Each product vector is orthogonal to the diagonal matching subspace because its effect is bounded by $I-M_0$. Its two coordinate supports are therefore disjoint. It occupies at most one of the cells $|1,2\rangle,|2,1\rangle$ and at most one of $|3,4\rangle,|4,3\rangle$. In the basis $\omega_a|a,\pi(a)\rangle$ write $s,t$ for these two compressed amplitudes, allowing zero. The difference of the probabilities of this refined outcome on $W$ and $V$ has magnitude at most $|d_a-d_b|\,|s t|/2$, by expanding the two squared amplitudes. The diagonal terms cancel. Across all rejecting terms, completeness gives $\sum(|s|^2+|t|^2)=4$ by taking the trace on the four matching cells. Hence $\sum|s t|\le2$. The total variation distance of the two outcome distributions is at most $D_*/2$. Even with optimal guessing, their conditional equal-prior success is at most $1/2+D_*/4$. Including the always correct identity label yields the claimed upper bound.

Choose a maximizing pair $a,b$ across the two cycles. The two remaining phases have the opposite sum and hence the same difference magnitude, since the squared sum and squared difference of two unit phases add to four. Alice measures the block $\{a,b\}$ and its complement. Bob checks whether his index lies in the same block. For matching blocks the parties compare their two individual indices exactly as below, so acceptance on the whole input space is precisely $M_0$. For different blocks, only $W,V$ survive with equal priors. After Bob measures the equal-amplitude basis on his two indices and sends his outcome, their two possible normalized Alice vectors have overlap of magnitude $|d_a+d_b|/2$. Their trace distance is $|d_a-d_b|/2$ on either block and either sign. Alice's equal-prior binary Helstrom measurement attains success $1/2+D_*/4$. The bound is therefore sharp on every input in this family.

## Antipodes across the cycles

Four unit phases with zero sum occur in opposite pairs. Indeed, their monic characteristic polynomial has zero cubic coefficient by the zero sum and zero linear coefficient because the sum of the inverses is its conjugate. If an antipodal pair crosses the cycles, the other two phases form a second cross-cycle antipodal pair. Partition the four indices into these pairs $A,B$. Each is a transversal of the two cycles, so $\pi$ exchanges $A$ and $B$.

1. Alice measures the two subspaces indexed by $A,B$ and sends the outcome. Bob measures the same two subspaces. On the identity label his block agrees with Alice's. On either other label their blocks differ.
2. If the blocks agree, Bob measures his individual index and sends it to Alice. She measures hers and reports the identity label exactly on equality. Any remaining agreeing-block outcome may be assigned to either of the other labels. On arbitrary input states the total identity effect is precisely $M_0$, since each accepted history has cumulative effect $|a,a\rangle\langle a,a|$ for its index.
3. If the blocks differ, write Alice's two indices as $a,b$. In that branch the two possible states are proportional to
$$
\omega_a|a,\pi(a)\rangle+\omega_b|b,\pi(b)\rangle
\quad\text{and}\quad
\omega_a d_a|a,\pi(a)\rangle+\omega_b d_b|b,\pi(b)\rangle.
$$
Bob measures the equal-amplitude plus and minus basis on his two indices and includes the outcome in his reply. Since $d_b=-d_a$, the two conditional Alice vectors are orthogonal for either outcome. Alice reads the label.

In both branches Alice sends the block and Bob sends one reply. Alice holds the answer.

## Antipodes within the cycles only

When there is no cross-cycle antipodal pair, the phases in their cycle order have the form $(d,-d,e,-e)$ with $e/d\notin\{1,-1\}$. Let $\mathcal L$ be the span of the four matching cells $|a,\pi(a)\rangle$. Use the orthonormal basis $\omega_a|a,\pi(a)\rangle$ there. The two unit hypotheses in $\mathcal L$ have coordinates
$$
w=(1,1,1,1)^T/2,\qquad v=(d,-d,e,-e)^T/2.
$$

Suppose a separable POVM $(M_0,M_W,M_V)$ discriminates the triple perfectly. Each positive rank-one product summand of $M_W$ lies in $\ker M_0$, since $0\preceq M_W\preceq I-M_0$. A product vector in this kernel has disjoint coordinate supports on the two parties, because each of its diagonal product coefficients vanishes. Consequently its compression to $\mathcal L$ occupies at most one cell in each cycle. For example, nonzero coefficients on both $|1,2\rangle$ and $|2,1\rangle$ would force both local vectors to have nonzero components on both 1 and 2.

Let $E$ be the compression of $M_W$ to $\mathcal L$. Thus $0\preceq E\preceq I_{\mathcal L}$, $Ew=w$, $Ev=0$, and $E_{12}=E_{34}=0$ in the four-cell basis. Let $\mathcal L_+$ be the span of the symmetric vectors within each cycle and $\mathcal L_-$ the span of the antisymmetric vectors. The zero within-cycle off-diagonal entries imply that the two restrictions of $E$ have the same trace. The first restriction has trace at least one because $w\in\mathcal L_+$ has eigenvalue one. The second has trace at most one because $v\in\mathcal L_-$ is in its kernel and its other eigenvalue is at most one. Both traces are therefore one.

In particular $w'=(1,1,-1,-1)^T/2$, the unit vector in $\mathcal L_+$ orthogonal to $w$, has zero expectation of $E$ and belongs to its kernel. Every compressed product summand of $M_W$ must be orthogonal to both $w'$ and $v$ by positivity. If that summand occupies a single cell in each cycle, write the two amplitudes as $s,t$. Orthogonality to $w'$ forces $s=t$. Orthogonality to $v$ then forces $(\pm\bar d\pm\bar e)s=0$, where the signs are the occupied cells. Since $e/d\notin\{1,-1\}$, both amplitudes vanish. The same conclusion holds if either cycle lacks a cell. Thus all summands compress to zero, contradicting $Ew=w$.

The set of separable three-label POVMs with this prescribed first effect is compact. Equal-prior success is continuous and would require perfect discrimination on every label to take the value one. Its maximum is therefore strictly below one. The statement covers limiting LOCC protocols with the prescribed effect.

## Example requiring feedback

Take $z=(3+4i)/5$, $W=X\oplus zX$ and $D=Z\oplus zZ$. Then $V=WD=XZ\oplus z^2XZ$. There are no cross-cycle antipodes in $(1,-1,z,-z)$, so the matching extension is impossible even by separable operations. The sharp equal-prior success under this fixed effect is $2/3+2/(3\sqrt5)$, since $D_*=|1+z|=4/\sqrt5$.

The original triple also has no one-way protocol in either direction. If a sender's rank-one effect is described by the encoding-coordinate vector $(u,v)$ in the two blocks, orthogonality on the receiver requires the traces of this projector against $W,V,D$ to vanish. Up to scalar factors of modulus one these equations have the form $u^*Q u+\eta v^*Qv=0$ for $Q=X,Y,Z$ and $\eta=z,z^2,z$, respectively. These three phases are nonreal. Their equations force all three Pauli expectations separately to vanish in each vector, impossible for a nonzero pure qubit vector. In the reverse direction transposing the encodings only changes Pauli signs or conjugates the corresponding phase convention, so the same obstruction applies. The [common-plane protocol](common-plane.md) nevertheless distinguishes this triple with feedback. It uses a different effect for the identity label.

## Constraint for any minimum-trace accepting effect

The fixed matching effect is one example of trace-four acceptance. More generally, normalize the designated encoding to the identity, and suppose a perfect finite-round LOCC protocol has label-zero effect $M$ of trace four. Every rank-one product summand of $M$ must saturate the maximally entangled overlap bound. It is therefore proportional to a projector onto $\bar x\otimes x$ for a unit vector $x$. Since the accepting effect annihilates the other two states, each such $x$ has zero expectation for $W$ and for $V$.

Refine the protocol histories to local Kraus outcomes. At any node, let $A\otimes B$ be its cumulative product effect and $C$ its sum of descendant effects accepting the identity. Every descendant with another reported label annihilates the identity state $\Phi_4$, so
$$
(A\otimes B)\Phi_4=C\Phi_4.
$$
The accepting descendants also decompose into matched product summands. Vectorizing the equality therefore gives
$$
BA^T=\sum_x c_x|x\rangle\langle x|\succeq0,\qquad c_x\ge0.
$$
In particular $B$ commutes with $A^T$ at every history. For the fixed effect $M_0$, matched product vectors in its range are just the coordinate-matched vectors, so $BA^T$ is diagonal. This constrains possible implementations of the binary test. The separation above concerns retaining that fixed operator and does not rule out other accepting effects or other protocols.

## A PPT extension of the same fixed effect

When there are no cross-cycle antipodes, keep the basis and vectors $w,v$ above and define
$$
v'=(d,-d,-e,e)^T/2 .
$$
The vectors $w,w',v,v'$ are an orthonormal basis of $\mathcal L$. Let $P_{\mathcal L}$ project onto the four matching cells and let $Q=I-M_0-P_{\mathcal L}$ project onto the eight cells outside the matching and diagonal. Define
$$
M_W=|w\rangle\langle w|+|v'\rangle\langle v'|+\tfrac12 Q,\qquad
M_V=|w'\rangle\langle w'|+|v\rangle\langle v|+\tfrac12 Q .
$$
Here the four coordinate vectors denote their embeddings in the gauged basis of $\mathcal L$. These effects are positive, complete the prescribed $M_0$, and identify all three hypotheses exactly.

On $\mathcal L$, each effect has diagonal entries $1/2$. Its off-diagonal entries within either cycle vanish because the symmetric and antisymmetric contributions cancel. The only possible coherences are between matching cells from different cycles. Each such entry has modulus at most $1/2$, including after undoing the basis gauge.

Partial transpose on Bob takes the coherence between $|a,\pi(a)\rangle$ and $|b,\pi(b)\rangle$ to the coherence between $|a,\pi(b)\rangle$ and $|b,\pi(a)\rangle$. As $a$ ranges over the first cycle and $b$ over the second, these four pairs partition the eight cells of $Q$. They give four independent two-by-two blocks with diagonals $1/2,1/2$ and off-diagonal modulus at most $1/2$. Every block is positive. The remaining matching cells retain their positive diagonal entries, and both effects vanish on the diagonal cells. Since $M_0$ is itself PPT, the three operators give a perfect PPT extension.

Thus for the same fixed operator $M_0$, the within-cycle phase pattern admits perfect PPT discrimination and has a strict success gap for separable measurements. Both cycle planes are common reducing planes of the relative unitaries, so the [common-plane protocol](common-plane.md) solves the unrestricted discrimination problem for every triple in this family.
