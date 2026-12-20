# Three maximally entangled states in local dimension four

**Either party can start.** Every triple of mutually orthogonal maximally entangled pure states on $\mathbb C^4\otimes\mathbb C^4$ can be distinguished perfectly from one copy by local operations and at most three classical messages, without additional shared entanglement. The final receiver learns the label. One further announcement suffices if both parties must know it. The optimal worst-case message count is between two and three.

[Paper (PDF)](paper/main.pdf) · [Standalone LaTeX](paper/main.tex) · [Source archive](paper/paper-source.tar.gz) · [Reproduction and Lean scope](verification.md) · [How to cite](#cite)

The [Lean 4 proof](lean/mathlib/AcceptanceDirect.lean) starts with arbitrary state amplitudes and derives exact normalized readout probabilities for either sender. See the [proof map and kernel replay](lean/mathlib/). This manuscript is an unrefereed preprint.

## Choosing a protocol

The three pairwise relative unitaries determine real subspaces in the six-dimensional exterior-square representation. Mutually perpendicular representatives give a one-message protocol. This includes every case of repeated relative spectrum.

Otherwise a real two-by-two compression $A$ has two distinct eigenlines. Their scores have opposite signs, and the successful line supplies a rank-two first projection with two usable outcomes. A trace polynomial of degree at most three determines Bob's binary filter on each outcome. Alice's qubit measurement then leaves orthogonal vectors for Bob's readout.

The [signed transfer tests](check_signed_transfer.py) include examples where the skew compression $A^T-A$ vanishes and $A$ has zero, one or two endpoint eigenvalues. The [exact Kraus replay](check_endpoint_tree.py) verifies a complete tree over the Gaussian rationals for the two-endpoint example. Section 5 identifies this triple with [Nathanson's family, Eq. (3)](https://arxiv.org/pdf/1310.4220#page=8) at $\omega=-i$, $\gamma=-(3+4i)/5$ up to local unitaries and phases. These finite examples supplement the general proof.

[Construct a numerical protocol](verification.md#construct-and-replay-a-tree) from three input matrices. The solver returns all local Kraus operators and reports floating-point errors after replaying the entire tree. Its message count describes the computed tree only. An exact one-way decision or minimum message count requires a separate argument.

The [one-way discriminant](directional-discriminator.md) gives the same verdict in either direction. Inputs where it is negative require feedback. On the explicit input with $m_{21}=-3/2$, the [exact node test](check_node_traces.py) selects a successful line and the [numerical replay](replay_node_protocol.py) checks all eight transcripts directly on the three original states.

## Earlier reductions and examples

These investigations led to the universal theorem. References to the unrestricted question as open in earlier dated notes describe their scope at the time.

A [primitive quaternionic family](spin-interpolation.md) has an exact three-message protocol across its full interpolation and an algebraic threshold for one-way discrimination.

[Aligning three local tags](imprimitive-tags.md) gives an irreducible rational triple with minimum message count two, even though starts on lines of either shared gate symmetry have a strict error gap. [Four rank-two effects](spin-continuation/README.md#four-rank-two-first-outcomes-under-general-complex-perturbations) give three-message protocols near two other triples, including perturbations that break their symmetries.

[Compression to the solved qutrit problem](qutrit-compression.md) fails on a dense relatively open set of simple irreducible inputs, even approximately on a single arbitrarily rare product outcome. This set includes a certified neighborhood with a two-message discrimination protocol.

A [conditional Gram matrix obstruction](gram-certificates.md) rules out a positive LOCC error certificate from every quadratic or positively homogeneous function of the conditional overlaps satisfying the local concavity test.

**When the first measurement leaves a qubit.** For any fixed orthogonal pure-state ensemble on a qubit and a qudit, arbitrarily small LOCC error implies an exact protocol with at most two messages. The proof bounds the two-message error by a constant times the fourth root of the error of the original protocol, uniformly in its round count. For the quaternionic branches above the spectral threshold is also exact for PPT measurements. A binary filter followed by an Alice basis measurement attains perfect LOCC success at or below the threshold. [Closure theorem](qubit-closure.md) · [Threshold proof](spin-completion.md) · [Explicit filters](spin-transition.md)

| Question | Result and evidence |
| --- | --- |
| Which input classes are settled? | At most two messages suffice for [reducible triples](common-plane.md), [product unitaries](product-protocol.md), [common real encodings](real-triples.md), and [jointly monomial encodings](monomial.md). There are [irreducible examples requiring feedback](product-tags.md) and [two-message examples outside the product and reducible classes](coherent-exclusion.md). |
| What can be learned about a single label? | Any chosen label has a [one-message verification test](binary-label.md) with minimum separable trace four. For a phased-permutation family, the [optimal success with a fixed accepting effect](matching-extension.md) is attained by two-message LOCC; PPT can attain one even where this restricted LOCC optimum is strictly smaller. |
| What can be reduced for every triple? | [Independent binary local measurements](independent-compression.md) preserve orthogonality and label probabilities and reduce supports to at most $2\times3$. An adaptive measurement gives at most $2\times2$. A [common flag](common-flag.md) supplies complementary output planes for two input rays. |
| How many rounds can help after a first effect of rank at most two? | The [qubit continuation criterion](qubit-continuation.md) converts every exact finite-round continuation to one Bob message, one Alice reply, and Bob's readout. The [closure result](qubit-closure.md) covers sequences of different unbounded-depth protocols as well. |
| Can general first effects beat projectors? | An [explicit irreducible triple and neighborhood](feedback-chart/) require exactly two messages with general effects and [exactly three with a projective first measurement](feedback-chart/projective-continuation/). An [independent dimension bound](binary-projective-limit.md) and a [certified protocol near a rational triple](feedback-interior.md) give related separations. |
| What if the conditional supports have equal principal angles pairwise? | The [isoclinic classification](isoclinic-branches.md) gives exact PPT and LOCC tests. Its exceptional form consists of [three Bell states with local tags](bell-tags.md). A [certified tagged ensemble](tagged-ppt.md) permits perfect separable discrimination and has a strict LOCC error gap. |
| Can either party safely start by giving two labels disjoint supports? | [Two overlap conditions](pair-projector.md) can always be arranged. The [exact covering certificate](pair-isolation/) excludes *all* first POVMs of this kind on one rational triple, even with global continuation. A different first plane [solves that input in three messages](spin-continuation/). The [invariant-plane trace bound](spectral-first.md) handles a separate class of first moves. |
| How does symmetry affect the first choice? | The same [rational input](spin-branch.md) defeats every first POVM whose effects are supported on invariant quaternionic lines, even allowing separable continuation and limits. For [block-permuting encodings](imprimitive-graph.md), a four-real-variable calculation gives an exact graph-filter criterion. |
| Can a detector witness disprove universal LOCC? | For the original triple, [all pure-state detector inequalities hold](detector-bound.md) for every Schmidt index and auxiliary dimension; this closes the [earlier search](detector-test.md). After a rank-two first projection the [exact first-index formula](branch-detector.md) can instead give a quantitative PPT obstruction. The [unfiltered Breuer–Hall tests](breuer-hall.md) all pass on the canonical perfect PPT measurement of the original triple. |

The [separable detector-cone test](separable-detector-cone.md) reduces a proposed unrestricted obstruction to three two-by-two matrix inequalities and bounds the discrimination error from its witness margin.

## Status check

The target quantifies over all orthogonal triples of pure maximally entangled states. The parties know the triple, may consume the input and have no other shared entanglement. Success means the correct label with probability one on **each** input.

- Nathanson gives dimension-four triples for which neither direction of one-way communication suffices, and two-way protocols for the examples. The same work gives PPT discrimination of every triple in this dimension. [Nathanson, Theorems 1 and 2 and Appendix](https://arxiv.org/pdf/1310.4220)
- Wang et al. handle triples drawn from the generalized Bell basis. Xiong et al. explicitly identify the arbitrary-triple question in their April 2026 revision. [Wang et al.](https://arxiv.org/abs/1703.08773) · [Xiong et al., introduction](https://arxiv.org/html/2403.10969v2)
- Lim gives a one-copy, two-message protocol in all sufficiently large dimensions. The bound involves unevaluated constants, and the discussion explicitly leaves smaller dimensions unresolved. [Lim, Theorem 1 and discussion](https://arxiv.org/html/2610.04288v1)
- Liu, Chen and Chen discuss an entanglement-assisted two-qubit no-go result in Section 3, a two-round protocol for their state set in Section 4 (Theorem 2), and a general cardinality bound in Section 5. The accessible abstract and publisher introduction do not state a universal protocol for unassisted ququart triples. The full hypotheses of Theorem 2 were unavailable in this check. [Publisher record and section preview](https://doi.org/10.1016/j.aop.2026.170432)

Searches included “three orthogonal maximally entangled states C4 C4 two-way LOCC”, “ququad triple one copy”, and work appearing after Lim's October preprint through 3 December 2026, including a further search for arbitrary ququart triples and unrestricted two-way protocols before the final proof. On 17 December 2026 we rechecked the primary sources and searched for subsequent unassisted one-copy protocols for arbitrary ququart triples. No earlier resolution was located in these searches. This is a dated search record, with no assertion of priority.

## A universal binary projective first measurement

Write the states as $(I\otimes U_j)\Phi_4$, where $\Phi_4=\sum_{k=0}^3 |k,k\rangle/2$. The Schmidt decomposition gives this representation in a fixed computational basis, and orthogonality says $\operatorname{tr}(U_j^*U_k)=0$ for $j\ne k$. An Alice effect $E$ gives the unnormalized conditional inner product $\operatorname{tr}(E^T U_j^*U_k)/4$. Thus it suffices to bisect the traces of the Hermitian real and imaginary parts of the three relative unitaries. These are six traceless Hermitians.

**Lemma.** For any six traceless Hermitian matrices $H_j$ of order four there is an orthogonal projection $P$ of rank two with $\operatorname{tr}(H_j P)=0$ for every $j$.

**Proof.** Take five Hermitian matrices
$$
(G_1,G_2,G_3,G_4,G_5)=(X\otimes I,Y\otimes I,Z\otimes X,Z\otimes Y,Z\otimes Z),
$$
where $X,Y,Z$ are the Pauli matrices. They square to the identity and anticommute in pairs. Put $G(x)=\sum x_aG_a$ for real $x\in\mathbb R^5$. Define the real linear map $D$ on bivectors by $D(e_a\wedge e_b)=iG_aG_b$ for $a<b$. In particular $D(x\wedge y)=i[G(x),G(y)]/2$. Set $L(\xi)_j=\operatorname{tr}(H_j D(\xi))$, which is real since both factors are Hermitian.

There must be a nonzero decomposable bivector in the kernel of $L$. To see this directly, suppose otherwise. At a real line $\ell=[x]$ with $x$ a unit representative, the tangent space of $\mathbb{RP}^4$ is $\mathrm{Hom}(\ell,\ell^\perp)$. The map $A\mapsto L(x\wedge Ax)$ is independent of the sign of $x$. It gives a continuous fiberwise injection of the tangent bundle into the trivial real rank-six bundle. Its orthogonal complement $N$ would have rank two. With $a$ the first Stiefel–Whitney class of the tautological line, the stable tangent bundle formula gives $w(T)=(1+a)^5$ in $\mathbb F_2[a]/(a^5)$. The Whitney product formula would give $w(N)=(1+a)^{-5}$. The coefficient of $a^3$ is $-35$, odd, so $w_3(N)\ne0$, impossible in rank two. The stable formula follows by adding $\mathrm{Hom}(\ell,\ell)$ to the displayed tangent space, giving five copies of the tautological line. [Characteristic-class formulas, Milnor and Stasheff, sections 3–4](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/milnor-stasheff2.pdf)

Normalize a simple kernel vector to $x\wedge y$ with $x,y$ orthonormal, rescaling as needed. Then $J=D(x\wedge y)=iG(x)G(y)$ is Hermitian and $J^2=I$. Conjugation by $G(x)$ negates $J$, so its two signs have equal multiplicity. Set $P=(I+J)/2$. Its rank is two, and the definitions give $\operatorname{tr}(H_j P)=0$. This proves the lemma.

The underlying real-bivector assertion also follows from the odd degree five of the Plücker Grassmannian $\mathrm{Gr}(2,5)$, an argument recorded by David Speyer in 2013. [Speyer's argument](https://mathoverflow.net/questions/121615/subspace-of-skew-symmetric-matrices-of-rank-four/121619) · [Fisher, proof of Proposition 1.4](https://www.dpmms.cam.ac.uk/~taf1000/papers/genus1pf.pdf)

Alice measures $P^T$ and $(I-P)^T$. Both preserve orthogonality by the trace formula, and the outcome probability is $2/4$ because Alice's marginal is $I/4$. Each normalized conditional state has two equal Schmidt coefficients. This is a single exact measurement with a one-bit message. For explicit algebraic input one can construct it by real polynomial feasibility in $x,y$: impose unit norms, orthogonality, and the six bilinear equations $L(x\wedge y)=0$. The proof establishes existence without an iteration or limit of communication protocols.

## When Bob can finish with one reply

On either branch write the normalized states as $\psi_j=(|0\rangle t_{j0}+|1\rangle t_{j1})/\sqrt 2$ in a common Alice basis, and let $T_j$ have the two orthonormal Bob columns $t_{j0},t_{j1}$. A finite feasibility test for a Bob measurement that eliminates at least one candidate on every outcome and preserves the remaining orthogonality is
$$
F_i\succeq0,\quad \sum_i F_i=I_4,\quad F_iT_i=0,\quad
\operatorname{tr}(T_j^*F_iT_k)=0\quad (\{i,j,k\}=\{1,2,3\},\ j<k).
$$
The last equations follow from completeness and exclusion alone: in the surviving cross overlap the other two effects each kill one label. This also gives a necessary and sufficient test for a Bob-to-Alice continuation on a two-dimensional Alice branch. [Proof and application](coherent-exclusion.md)

Necessity follows by assigning each outcome to one excluded label and summing effects. Sufficiency follows by taking those effects as the measurement. Moreover each nonzero $F_i$ can be refined into rank-one effects preserving the same equations. Normalize by trace within $\ker T_i^*$ and take extreme points of the compact convex set cut out by trace one and the last complex equation. A rank-$r$ extreme point requires $r^2\le3$: otherwise a nonzero Hermitian perturbation on its support preserves the three real constraints, and both sufficiently small signs preserve positivity. Finite-dimensional convexity gives a finite decomposition. After Bob measures these rank-one effects, the surviving Alice vectors are orthogonal and Alice can read the label. Thus feasibility on both branches is sufficient for an exact protocol with two messages, Alice to Bob and Bob to Alice, with the answer at Alice. The feasibility conditions test **this continuation only**.

## Two first measurements on the same triple

Take $U_j=I_2\otimes V_j$ for $V_j\in\{I,X,Z\}$. The state factors into a known Bell pair on the first qubits and a labeled Bell state on the second qubits. Both of the following measurements have rank-two outcomes and preserve the three orthogonalities.

1. Alice measures her first qubit in the computational basis. On either outcome the first pair becomes a known product, leaving the three two-qubit Bell states. For any positive separable effect $M$ and any Bell state $b$, $\langle b|M|b\rangle\le\operatorname{tr}(M)/2$, by the Schmidt coefficients on each rank-one product summand. Summing the three label effects gives equal-prior success at most $4/(2\cdot3)=2/3$. Product ancillas can be absorbed into these separable effects on the second pair. The separable cone is closed in finite dimensions, so the same strict gap covers unlimited rounds and limits of LOCC measurements after this first step.
2. Alice measures parity of her two bits. Write $S$ for the observed parity subspace. Labels $I,Z$ have Bob support $S$ and label $X$ has support $S^\perp$. Bob measures the equal-weight plus and minus vectors on the two computational strings of each parity. His parity distinguishes $X$ from the other two. For $I,Z$ each Bob vector produces orthogonal Alice vectors because the two strings in $S$ have opposite second bits. Sending his outcome lets Alice finish. The procedure consumes one input with two classical messages. The exact integer check below verifies all branches.

This also tests the idea of choosing an arbitrary extreme orthogonality-preserving first effect. The trace-normalized bad effects are extreme: on each support, orthogonality forces the traces against $X,Z,XZ$ to vanish. The Hermitian matrix is then scalar, so the normalized slice on that support is a singleton. A positive convex decomposition cannot extend beyond the support. The first measurement is therefore a genuine failure of that selection rule. It supplies no negative conclusion about alternative protocols for the original input.

## Reproducing the parity example

Run `python3 check_branches.py` from this directory. It uses unnormalized integer amplitudes to test orthogonality, branch weights and perfect final discrimination in the parity protocol. The [Lean directory](lean/) documents the universal proof and earlier examples.

The early parity example illustrates why a valid first measurement needs a separate continuation proof. The [universal construction](paper/main.pdf) selects such a measurement and bounds the total message count.

## Cite

The [earlier version at `a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/12-locc-triples) uses a dense family followed by compactness. The present revision treats singular inputs directly. For a permanent link, use the GitHub permalink of the version consulted.

```bibtex
@misc{AbdulHadi2026LoccTriples,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Three classical messages suffice to distinguish three orthogonal maximally entangled ququart states},
  year         = {2026},
  howpublished = {Unrefereed preprint, revised December 2026},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/main/problems/12-locc-triples}
}
```
