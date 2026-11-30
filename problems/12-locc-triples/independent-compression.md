# Independent local compression to dimension two by three

**Theorem.** For any orthogonal triple of maximally entangled states in local dimension four, the parties can choose two binary local measurements in advance, with no message needed to choose either measurement. Every joint outcome of positive probability occurs with the same probability on all three inputs and leaves three mutually orthogonal states supported in local dimensions at most two and three. Alice's two effects are complementary rank-two projectors. Bob's effects have rank at most three.

Write the inputs as $(I\otimes U_i)\Phi_4$, with $\Phi_4=\sum_{a=0}^3|a,a\rangle/2$. Use transposed coordinates for Alice's effects, so $P$ represents the physical effect $P^T$. By the [rank-two first-measurement lemma](README.md), choose an orthogonal projection $P$ of rank two such that $\operatorname{tr}(U_i P U_j^*)=0$ for $i\ne j$. The same equality holds with $P$ replaced by $I-P$.

On the 16-dimensional real vector space of Hermitian Bob matrices, impose the equations
$$
\begin{aligned}
\operatorname{tr}D&=0,\\
\operatorname{tr}(D U_iU_j^*)&=0,&
\operatorname{tr}(D U_i P U_j^*)&=0 & (0\le i<j\le2),\\
\operatorname{tr}\bigl(D(U_i P U_i^*-U_0 P U_0^*)\bigr)&=0
&& (i=1,2).
\end{aligned}
$$
The middle line supplies at most twelve real equations and the other lines supply three. There is a nonzero solution $D$. Its trace is zero, so its smallest and largest eigenvalues satisfy $\lambda_{\min}<0<\lambda_{\max}$. Put
$$
t_+=-1/\lambda_{\min},\qquad t_-=-1/\lambda_{\max}.
$$
The matrices $I+t_+D$ and $I+t_-D$ are positive and singular. With $w_+=-t_-/(t_+-t_-)$ and $w_-=t_+/(t_+-t_-)$, Bob's two effects $B_\pm=w_\pm(I+t_\pm D)$ are positive, singular, and sum to $I$.

Use the positive square roots as local Kraus operators. For either transposed Alice effect $A\in\{P,I-P\}$ and either Bob effect $B$, the conditional inner products, up to swapping their two label indices, are
$$
\frac14\operatorname{tr}(B U_i A U_j^*).
$$
The off-diagonal entries vanish for $A=P$ by construction and for $A=I-P$ by subtracting the $P$ equation from the unfiltered equation. The diagonal entries are independent of $i$ for $A=P$ by the last line of constraints and $\operatorname{tr}(U_i P U_i^*)=2$. For $A=I-P$ use $\operatorname{tr}(B U_i U_i^*)=\operatorname{tr}B$ and subtract the $P$ probability. Thus a zero joint outcome can be discarded on all inputs, and positive outcomes obey the stated compression. Because the two instruments act on separate parties and were fixed in advance, their order does not matter.

## Adaptive compression and the continuation question

If Bob may choose his measurement after learning Alice's outcome $A$, orthogonality alone permits Bob to reduce his support to dimension at most two. Intersect the positive cone with trace one and the six real equations $\operatorname{tr}(B U_i A U_j^*)=0$ for $i<j$. This compact convex set contains $I/4$. A rank-$r$ extreme point has $r^2\le7$, since otherwise a nonzero Hermitian perturbation on its support preserves the trace and all six equations, and both sufficiently small signs preserve positivity. Decompose $I/4$ into finitely many extreme points and multiply by four to obtain a POVM with ranks at most two. This adaptive argument does not impose equal label probabilities.

The [common-flag construction](common-flag.md) gives additional geometry: there are orthogonal input vectors $x,y$ and a Bob plane $S$ with $U_i x\in S$ and $U_i y\in S^\perp$ for every label. It yields compatible binary measurements with support at most three by three. The dimension argument here lowers one side to two and gives equal label probabilities, without requiring that common flag. Neither compression guarantees a final discrimination strategy. In particular, orthogonal triples of two-qubit Bell states need not admit discrimination by local operations and classical communication, so the adaptive support bound alone does not finish the task.
