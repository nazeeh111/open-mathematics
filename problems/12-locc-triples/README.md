# Three maximally entangled states in local dimension four

**Partial result · 29 November 2026.** Every instance admits a two-outcome local projective measurement with both outcomes of rank two. Each outcome has probability one half for every label and preserves all three pairwise orthogonalities. The remaining task is to discriminate the conditional states. A worked example below shows that the choice of projection can determine whether this is possible, even with arbitrarily many subsequent rounds.

**Which triples remain?** Every [reducible triple](spectral-reduction.md) is perfectly distinguishable within two messages. A common eigenline, or a repeated eigenvalue of any pairwise relative unitary, suffices for one message. More generally, [one hollow ray extends to an entire one-way basis](hollow-ray.md). A counterexample must be irreducible, have three simple relative spectra, and lack a hollow ray in both directions. The spectral reduction gives a dense family to test for a uniform bounded-round protocol or a strict unrestricted error gap.

**Every individual label can be verified with one message.** For any chosen label there are two local bases whose outcomes coincide exactly on that label. The accepting separable projector has minimum possible trace four. The measurement can erase the distinction between the two rejected labels. [Proof, construction, and example](binary-label.md)

**A symmetry restriction can lose even with unlimited feedback.** An [explicit irreducible rational triple](spin-branch.md) has a positive error gap whenever every first effect is supported on a two-dimensional complex plane invariant under its quaternionic symmetry. The gap holds in either direction, even with separable continuation. The same input has a [perfect three-message protocol](spin-continuation/) using first planes exchanged by the symmetry. The exact certificate verifies all ten Bob effects and their positive completeness weights.

Two families have complete finite protocols. Every triple with a [common reducing two-plane](common-plane.md) and every [product-unitary triple](product-protocol.md) is distinguishable with at most two classical messages. An [explicit irreducible product example](product-tags.md) requires communication in both directions. Another example there defeats the tag-only exclusion step and is resolved by a joint local measurement. A [three-effect exclusion identity and worked example](coherent-exclusion.md) give a two-message protocol outside both families, also impossible in either one-way direction. Arbitrary triples remain open.

Two further classes admit finite protocols. [Common real encodings](real-triples.md) need at most two messages, and one message suffices when their real determinants have mixed signs. A finite linear-algebra test recognizes this class up to label phases. [Jointly monomial encodings](monomial.md) also need at most two messages, with one message sufficient for every irreducible member. The monomial example in the proof shows that two messages are sometimes necessary.

For a rank-two projective first measurement commuting with a relative unitary, a [two-qubit trace bound](spectral-first.md) gives an exact continuation criterion. Any nonzero mass of the third conditional state in the shared two-qubit support forces an explicit positive error, even for separable continuations.

**Limit of the first-move strategy.** A [dimension bound and support classification](binary-projective-limit.md) prove that on a nonempty open set neither party can start with any projective measurement on the four-dimensional input and achieve perfect discrimination after one reply. Even limiting success stays strictly below one within that class for each such triple. The proof is nonconstructive and leaves general POVMs and additional rounds open.

**General first measurements can succeed where projectors fail.** A [certified two-message protocol](feedback-interior.md) works throughout an explicit neighborhood of a rational triple. A nonempty open subset admits no projective-first protocol with one reply in either direction. The root and weight certificates use exact rational bounds; a separate product-detector certificate checks strict interior feasibility for separable discrimination at the center.

An [explicit irreducible triple with simple relative spectra](feedback-chart/) certifies this separation at the same specified input. A general first measurement and one reply suffice, while neither party can start projectively and finish with one reply. Exact interval and covering certificates establish both conclusions throughout a stated neighborhood.

For every triple, [two fixed binary local measurements](independent-compression.md) preserve orthogonality and label probabilities on every joint outcome while reducing the local supports to at most $2\times3$. With an adaptive reply the supports can be reduced to $2\times2$. A separate [common flag theorem](common-flag.md) identifies orthogonal input rays whose images under all three encodings lie in complementary output planes. These reductions leave the discrimination of the conditional triples open.

The same [explicit triple has an exact three-message projective-first protocol](feedback-chart/projective-continuation/). Three messages are optimal under the projective-first restriction, while a general first measurement needs exactly two. The separation in these exact message counts holds throughout a certified neighborhood of the triple.

**How many messages can help after compressing Alice to a qubit?** Every exact finite-round continuation then reduces to Bob sending one measurement outcome, Alice sending one projective outcome, and Bob reading the label. The [proof and finite convex feasibility test](qubit-continuation.md) apply to all rank-at-most-two first effects and to a fixed countably branching protocol that recovers the correct label almost surely from the full transcript. The criterion leaves open whether every original triple admits a successful first measurement of this kind.

The [Breuer–Hall positive-map calculation](breuer-hall.md) shows that the canonical perfect PPT measurement passes this entire unfiltered family on either side, for all triples. This rules out that proposed strengthening of the PPT test as an unrestricted counterexample strategy.

The [pure-state detector inequalities](detector-bound.md) hold at every Schmidt index and all auxiliary dimensions for any $m\le d$ orthogonal maximally entangled states in local dimension $d$. This analytic bound closes the [earlier detector search](detector-test.md) for an unrestricted counterexample.

Nazeeh Abdul-Hadi specified the dimension-four, one-copy target, the resource and limiting conventions to check, and the verification and publication criteria. OpenAI Codex with GPT-6-family research and review agents performed the literature search, developed and checked the partial argument, and prepared the artifacts. The results here are partial, with no claim of priority.

## Status check

The target quantifies over all orthogonal triples of pure maximally entangled states. The parties know the triple, may consume the input and have no other shared entanglement. Success means the correct label with probability one on **each** input.

- Nathanson gives dimension-four triples for which neither direction of one-way communication suffices, and two-way protocols for the examples. The same work gives PPT discrimination of every triple in this dimension. [Nathanson, Theorems 1 and 2 and Appendix](https://arxiv.org/pdf/1310.4220)
- Wang et al. handle triples drawn from the generalized Bell basis. Xiong et al. explicitly identify the arbitrary-triple question in their April 2026 revision. [Wang et al.](https://arxiv.org/abs/1703.08773) · [Xiong et al., introduction](https://arxiv.org/html/2403.10969v2)
- Lim gives a one-copy, two-message protocol in all sufficiently large dimensions. The bound involves unevaluated constants, and the discussion explicitly leaves smaller dimensions unresolved. [Lim, Theorem 1 and discussion](https://arxiv.org/html/2610.04288v1)
- Liu, Chen and Chen discuss assistance for a two-qubit input and give a two-round construction. The accessible publisher preview specifies a nonmaximally entangled auxiliary pair in Section 3. Tensoring a target with that pair gives a nonuniform marginal, outside the present maximal-entanglement hypothesis. The full hypotheses of their Theorem 1 were inaccessible in this check. [Publisher record and section preview](https://doi.org/10.1016/j.aop.2026.170432)

Searches included “three orthogonal maximally entangled states C4 C4 two-way LOCC”, “ququad triple one copy”, and work appearing after Lim's October preprint through 29 November 2026. No existing resolution of the exact dimension-four problem was located.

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

## Reproduction and remaining question

Run `python3 check_branches.py` from this directory. It uses unnormalized integer amplitudes to test orthogonality, branch weights and perfect final discrimination in the parity protocol. The [Lean directory](lean/) records its separate formal scope.

The binary first measurement, the conditional feasibility criterion and the worked example have exact finite scope. The dimension bound excludes a universal projective first measurement with a successful single reply. Finding a more general first instrument or a longer protocol, or ruling out unrestricted LOCC, remains open. On the negative side, a witness that excludes separable discrimination of an **original** triple would exclude even the closure of LOCC. The Bell bound above applies only after one particular first measurement. The record establishes no decision for arbitrary finite rounds, for exact protocols with unbounded rounds, or for limiting perfect success.
