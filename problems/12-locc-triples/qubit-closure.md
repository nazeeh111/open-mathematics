# Vanishing LOCC error on a qubit–qudit ensemble implies an exact finite protocol

Let $m\ge2$ fixed normalized pure states $\psi_i$ be given on Alice's qubit and Bob's $n$-dimensional system, with equal priors. If finite-round LOCC can discriminate them with error tending to zero, they admit an exact protocol with at most two messages: one Bob measurement, an Alice basis measurement selected by his outcome, and Bob's final readout. At most $n^2$ Bob outcomes suffice for exact discrimination. A sequence of distinct protocols of unbounded depths is covered. Equal-prior error tending to zero is equivalent to error tending to zero on each label for a fixed finite ensemble.

Consequently the [finite convex test](qubit-continuation.md) also decides perfect discrimination in the finite-output closure of LOCC for these ensembles. The argument below gives a uniform error comparison before taking a limit. It does not assert that the optimal strictly positive error is attained in two messages.

## A reference distribution on protocol histories

Refine local instruments to single Kraus outcomes, keeping the original guesses. This can retain a Kraus index in the transcript while subsequent operations ignore it. At a node the cumulative effect on the input is a positive product $E_A\otimes E_B$, even if private local ancillas enlarge the current laboratory spaces. Use the outcome distribution for the maximally mixed input as a mathematical reference. The node probability is $p=\operatorname{tr}E_A\,\operatorname{tr}E_B/(2n)$. Ignore zero-probability nodes, which have zero input effect. Write $A=E_A/\operatorname{tr}E_A$, $B=E_B/\operatorname{tr}E_B$. At an Alice step $B$ is fixed and the child effects on Alice sum to the parent effect. Thus their normalized $A$ has conditional mean equal to the parent $A$. The analogous assertion holds at a Bob step. In particular $A,B$ and $A\otimes B$ are bounded martingales under this reference distribution. These normalized local effects are distinct from the conditional quantum states.

Write $L=\binom m2$ and set
$$
 f(A,B)=\big(\langle\psi_i|A\otimes B|\psi_j\rangle\big)_{i<j},
 \qquad u_i(A,B)=\langle\psi_i|A\otimes B|\psi_i\rangle .
$$
Use the Euclidean norm on $f$, treating complex coordinates as pairs of real numbers. At a terminal node with guess $g$, each $|f_{ij}|^2\le u_i u_j$, and at least one of $i,j$ is wrong. Each $u_i\le1$. For an original protocol of mean error $\epsilon$,
$$
 \mathbb E\sum_{i\ne g}u_i=\frac{m}{2n}\epsilon,\qquad
 \mathbb E\|f_{\rm end}\|^2\le v^2,\qquad
 v=\sqrt{\frac{m(m-1)}{2n}\epsilon}.
$$
For a vector martingale, expected squared increments sum to its final second moment minus its initial second moment. This follows by expanding each squared norm and using zero conditional mean of the increment. It applies to a stopped finite tree by keeping absorbed histories fixed to the final depth.

## Stopping before Alice can accumulate a large change

Let $A_0=I_2/2$, let $\ell(B)=f(A_0,B)$, and let $D_B:X\mapsto f(X,B)$ on the three-real-dimensional space of traceless Hermitian qubit matrices with the Frobenius norm. Put
$$
 s(B)=\min_{\|X\|_F=1,\ X=X^*,\ \operatorname{tr}X=0}\|D_BX\|.
$$
Stop at the first node with $s(B)\le\delta$, or at termination if no such node precedes it. Denote the stopping time by $\tau$, giving the cutoff priority in a tie. At any Alice step before stopping, $\Delta f=D_B\Delta A$, so $\|\Delta f\|\ge\delta\|\Delta A\|_F$. At Bob steps $\Delta A=0$. Applying the squared-increment identity to $A$ and $f$ gives
$$
 \mathbb E\|A_\tau-A_0\|_F^2\le v^2/\delta^2,\qquad
 \mathbb E\|f_\tau\|^2\le v^2.
$$
For fixed $B$, each coordinate of $f(X,B)$ has magnitude at most $\|X\|_F$ because $\|B\|_{\rm op}\le1$. Consequently
$$
 \mathbb E\|\ell(B_\tau)\|\le v+\sqrt L\,v/\delta.
$$
The bounds involve no factor depending on the number of rounds.

## A two-message approximation

Bob uses the POVM with effects $n p_h B_h$ from the stopped histories $h$. It is complete because $\mathbb E B_\tau=I_n/n$. At an ordinary terminal history Bob may return its old guess. The error contribution from these histories is at most
$$
 \epsilon+\frac{2n}{m}(m-1)v/\delta.
$$
Indeed replace $u_i(A_h,B_h)$ by $u_i(A_0,B_h)$ for each wrong label at cost at most $\|A_h-A_0\|_F$, and multiply the reference average by $2n/m$.

At a cutoff history choose a unit minimizing $X$ in the definition of $s(B_h)$. Alice measures the two rank-one projections $A_0\pm X/\sqrt2$ after Bob sends $h$. For either sign the conditional Bob vectors have off-diagonal Gram entries $f(A_0\pm X/\sqrt2,B_h)$ before multiplication by the common POVM scale $np_h$. Their Euclidean norm is at most $\|\ell(B_h)\|+\delta/\sqrt2$.

For completeness, given unnormalized vectors with Gram matrix $C$, their square-root measurement has total unweighted error $\sum_{i\ne j}|(\sqrt C)_{ij}|^2$. This follows from the polar decomposition of the matrix of columns and also holds on a singular support. The sum is at most $\|\sqrt C-\sqrt{\operatorname{diag}C}\|_F^2\le\|C-\operatorname{diag}C\|_1$. For the latter inequality, put $S=\sqrt C$, $T=\sqrt{\operatorname{diag}C}$ and $Z=S-T$. Testing $C-\operatorname{diag}C=SZ+ZT$ on $\operatorname{sign}Z$ bounds its trace norm below by $\operatorname{tr}|Z|(S+T)$. Subtracting $\operatorname{tr}Z^2$ leaves the nonnegative $2\operatorname{tr}(Z_+T+Z_-S)$, where $Z_\pm$ are the positive and negative parts. Finally $\|C-\operatorname{diag}C\|_1$ is bounded by $\sqrt{2m}$ times the Euclidean norm of the upper off-diagonal entries.

After Alice sends the sign, Bob can use this measurement. Summing over the two signs and over stopped nodes, the resulting error $\epsilon_2$ satisfies
$$
 \epsilon_2\le \epsilon+
 \frac{2n}{m}\left[(m-1)\frac v\delta+
 \sqrt{2m}\left(v+\sqrt L\,\frac v\delta+\frac{\delta}{\sqrt2}\right)\right].
$$
Choosing $\delta=\epsilon^{1/4}$ for $\epsilon>0$ gives $\epsilon_2=O_{m,n}(\epsilon^{1/4})$. For zero error use the exact stopping argument or let $\delta$ decrease to zero. The protocol data can be chosen from finite trees. General outcome measures give the same averages; measurable minimizers are obtainable in finite dimensions, or one may choose from a countable dense set of axes with arbitrarily small additional error.

## From a sequence to an exact protocol

A normalized Bob effect $B$, an ordered qubit basis, and Bob's two possible final $m$-outcome POVMs range over compact spaces. The equal-prior error contribution $e$ for these data, using $\sqrt B$ as the local filter, is continuous and nonnegative. The pairs $(B,e)$ therefore have compact convex hull. A two-message protocol gives a convex combination with first coordinate $I_n/n$ and second coordinate its total error divided by $n$. A terminal guess fits these data by using a constant final measurement. If the errors approach zero, the hull contains $(I_n/n,0)$. Every positive-weight term of a representing combination has zero error. The resulting effects lie in the trace-one hyperplane of real dimension $n^2-1$, where at most $n^2$ are needed to represent $I_n/n$. Scaling by $n$ gives the finite exact protocol.

The argument applies to finite-round protocols of arbitrary finite depths and to their limits. A compatible countable-round protocol with a measurable transcript decoder can also be approximated in mean error by a decoder on finite prefixes: the conditional label probabilities converge to those given the entire transcript. This includes protocols that halt almost surely. The result concerns perfect discrimination of a specified ensemble, not closure of arbitrary LOCC instruments.

## Consequences for the ququart problem

For the original maximally entangled triples, the same closure implication holds within the class whose first local effects all have rank at most two. On an Alice outcome write its trace-normalized transpose as $XX^*$ with $X$ of size $4$ by $2$ and $\|X\|_F=1$. The three normalized branch matrices are $U_i X$; the outcome probabilities are label independent. The best continuation success in the closure of LOCC is continuous in $X$, since the mean trace distance bounds the change in success uniformly over all POVMs. The space of $X$ is compact. In a sequence with success tending to one, pass to a weak limit of the distributions of $X$ weighted by the first outcomes. Their $XX^*$ barycenter is $I_4/4$. The nonnegative limiting error integrates to zero, so the limit is supported on closure-perfect branches. Such branches are orthogonal and, by this theorem, admit a finite two-message continuation. A finite convex decomposition now gives an exact protocol with at most three messages overall. Swapping the parties gives the other initiating direction.

In particular, the [Bell states with tags](bell-tags.md) have a strict LOCC error gap whenever the tag Bloch vectors fail to enclose the origin, even allowing limits of unbounded rounds. This includes a [strict-interior tagged example with perfect separable discrimination](tagged-ppt.md). Higher-rank first measurements on the original ququart input are outside the rank-two-first conclusion.

The [Lean variance certificate](lean/mathlib/TreeVariance.lean) verifies the finite-split identity, stopped-tree telescoping, and comparison of squared increments. The estimates for the quantum overlaps and the operational compression into two messages are proved above.
