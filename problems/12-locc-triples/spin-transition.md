# A hands-on transition for one quaternionic first measurement

Fix $a=3/5$, $b=4/5$. For $0<\ell<1$, put $e=\sqrt{1-\ell^2}$ and $k_\ell=e\mathbf i+\ell\mathbf k$. Consider the quaternionic unitary encodings
$$
U_0=I,\qquad
W=\begin{pmatrix}a\mathbf i&b\\b&a\mathbf i\end{pmatrix},\qquad
V=\begin{pmatrix}a\mathbf j&-b k_\ell\\b k_\ell&-a\mathbf j\end{pmatrix}.
$$
A quaternion is represented as a complex two-by-two matrix by the convention in [spin-branch.md](spin-branch.md), so these are complex ququart encodings. Each has orthonormal quaternionic columns. For $V$, the cross-column inner product is $ab(\mathbf j k_\ell+k_\ell\mathbf j)=0$; the check for $W$ is immediate. Their real quaternionic traces, and the real trace of $W^*V$, vanish. Thus the three normalized ququart maximally entangled states are pairwise orthogonal.

Alice's specified first measurement projects onto the two coordinate quaternionic lines, equivalently the two coordinate complex two-planes. Both outcomes preserve orthogonality and occur with probability $1/2$ for every label. On the first outcome the normalized quaternionic column vectors are
$$
q_0=(1,0)^\top,\qquad q_1=(a\mathbf i,b)^\top,\qquad
q_2=(a\mathbf j,b k_\ell)^\top.
$$
On the second outcome, swapping Bob's two quaternionic coordinates gives $q_0,q_1,-q_2$. The sign of the last candidate is irrelevant, so the same continuation applies with Bob's diagonal effects swapped back.

## The exact threshold

The three off-diagonal Gram entries on the first branch are
$$
q_0^*q_1=a\mathbf i,\qquad q_0^*q_2=a\mathbf j,\qquad
q_1^*q_2=b^2e\mathbf i+(b^2\ell-a^2)\mathbf k.
$$
The three columns $q_i$ have norm one. Therefore the cubic quantity used in the [subcritical completion argument](spin-completion.md) is
$$
D(I)=1-\sum_{j<k}|q_j^*q_k|^2
=2a^2(b^2\ell-a^2).
$$
The sign changes exactly at
$$
\ell_* = a^2/b^2 = 9/16.
$$
Equivalently, the squared support-Bloch sum is
$$
\|N\|^2=1-4D(I)=\frac{1273-1152\ell}{625}.
$$

- For $0<\ell<9/16$, this specified first measurement leaves branches with $\|N\|>1$. The [first-index detector and its PPT implication](branch-detector.md) give a strict PPT discrimination gap on each branch. Consequently no LOCC continuation, even in closure, completes this first measurement perfectly.
- At $\ell=9/16$, the three imaginary Gram vectors lie in the $\mathbf i,\mathbf j$ plane. Alice can immediately measure the perpendicular $\mathbf k$ Bloch axis and send her result to Bob. Refining the initial coordinate projection by this measurement produces a single one-way projective protocol for the original triple.
- For $9/16<\ell<1$, the explicit filtering protocol below completes both first outcomes with two further messages.

The below-threshold obstruction is for the **specified coordinate first measurement**. It is not a no-go result for the original uncompressed triple.

## Explicit filters above threshold

Let
$$
r=\frac{a^2}{b^2\ell}=\frac9{16\ell}\in(0,1).
$$
After the first coordinate outcome, Bob measures the quaternionic diagonal effects
$$
F_0=\operatorname{diag}(1,r),\qquad
F_1=\operatorname{diag}(0,1-r).
$$
They are positive and sum to the identity; Bob uses their positive square roots as Kraus operators. They preserve all three orthogonalities because the real parts of every weighted Gram overlap vanish.

For outcome 0, the weighted overlaps are
$$
q_0^*F_0q_1=a\mathbf i,\qquad
q_0^*F_0q_2=a\mathbf j,\qquad
q_1^*F_0q_2=\frac{a^2e}{\ell}\mathbf i.
$$
The filter has canceled the $\mathbf k$ component exactly. Bob sends his outcome, and Alice measures the $\mathbf k$ Bloch axis. Her two outcomes leave three mutually orthogonal Bob vectors, so Bob reads the label after receiving her outcome.

For outcome 1, label 0 is eliminated, and
$$
q_1^*F_1q_2=(1-r)b^2(e\mathbf i+\ell\mathbf k).
$$
Alice now measures the perpendicular $\mathbf j$ axis. After she sends her outcome, Bob distinguishes the two remaining orthogonal vectors.

In the complex convention $\mathbf i\mapsto iZ$, $\mathbf j\mapsto iY$, $\mathbf k\mapsto iX$, these are ordinary Alice measurements in the $X$ basis $(1,\pm1)/\sqrt2$ and the $Y$ basis $(1,\pm i)/\sqrt2$, respectively. For the complementary initial outcome Bob uses $\operatorname{diag}(r,1)$ and $\operatorname{diag}(1-r,0)$; Alice's same two basis choices work. The full communication sequence is Alice's coordinate outcome, Bob's filter outcome, and Alice's qubit outcome: three classical messages, followed by Bob's local readout.

### A completely rational instance

At $\ell=4/5$ one has $e=3/5$ and
$$
F_0=\operatorname{diag}(1,45/64),\qquad
F_1=\operatorname{diag}(0,19/64).
$$
All encoding coefficients and effects are rational quaternionic matrices. On either initial branch Bob's conditional outcome probabilities are
$$
\Pr(0\mid0)=1,\quad \Pr(1\mid0)=0,\qquad
\Pr(0\mid1)=\Pr(0\mid2)=81/100,\quad
\Pr(1\mid1)=\Pr(1\mid2)=19/100.
$$
Alice's final two outcomes have equal conditional probabilities on every surviving label. The protocol is specified by these effects and the two explicit qubit bases; no numerical root selection or gluing solver is required.

## Conditional communication scope

For any $0<\ell<1$, the three Bob support Bloch vectors are linearly independent. The first support projector has only its diagonal Bloch component. The upper-right quaternionic entries of the other two projectors are
$$
ab\mathbf i,\qquad ab(e\mathbf k-\ell\mathbf i).
$$
Since $a,b,e$ are nonzero, their off-diagonal directions are independent; together with the first projector's diagonal component they prove the claim. A Bob-first one-way protocol on this conditional $2\times4$ branch would require zero in the convex hull of these support Bloch vectors: rank-one reply effects must exclude a label, and averaging their Kramers partners gives scalar multiples of that label's complementary support projector. Linear independence excludes this. Thus a Bob-to-Alice single message cannot finish the conditional branch anywhere in the open parameter interval.

When $\ell\ne9/16$, the three imaginary Gram vectors are also linearly independent. A nontrivial qubit-first orthogonality-preserving effect would require a Bloch axis perpendicular to all three, so an Alice-first one-way continuation is impossible too. Above threshold the displayed two-message conditional protocol is therefore sharp for the conditional ensemble. At threshold only Alice's one-way direction succeeds. These statements do not determine the minimum number of messages available to an alternative first measurement on the original ququart ensemble.

## Verification

Run `python3 check_spin_transition.py`. The standard-library rational checker verifies the encoding identities, both initial branches, the filter completeness and weighted overlaps, and the rational outcome probabilities at $\ell=4/5$. It also checks a rational below-threshold instance and the exact scalar threshold formula. The analytic argument above covers the full interval.
