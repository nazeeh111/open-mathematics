# Comparing two paths through the same rectangle

## What the second path remembers

The longer policy starts with $k$ places and $M$ passes. It moves
towards smaller budgets. A second path runs in the opposite direction.
It starts with one place and one pass. Its random choices record how
much **one extra observation** is worth in the shorter game.

This gives a comparison by a sum over meetings of the two paths.
There is no need to carry a probability of a missing offer from one
meeting to the next. The terms in the sum can have either sign.
A bound on their sum is still needed. This note does not use the
computer-assisted coverage calculation as a premise.

Let $N=k+M$, $M\ge2$, $n=N-1$, $r=v_{k,N}$ and $C=k(1-r)$.
Use the calibrated longer policy of Proposition 2.1 of
[the paper](comparison.pdf). It makes exactly $k$ selections.
At node $s$ with $j,b\ge1$ places and passes left, write $p_s$
for its take probability and $\pi_s$ for the chance of reaching it.
A node can retain its entire decision history.

Fix **any** law in the shorter game. Divide its rewards by the mean
so the new mean is one. Use this law to compute the optimal expected
online reward $V_{t,j}$ with $t$ draws and $j$ places. The time
increment is

$$
h_{t,j}=V_{t,j}-V_{t-1,j}.
$$

It is zero at $j=0$ and one at $j\ge t$. For $t\ge2$,

$$
 h_{t-1,j-1}\le h_{t,j}\le h_{t-1,j}.
$$

Indeed the two continuation rewards in the Bellman maximum increase
by $h_{t-1,j-1}$ and $h_{t-1,j}$ when one adds a draw. The increase
in their maximum lies between these two numbers, also after integrating.
Induction starting at $t=1$ proves the inequalities and monotonicity
in $j$. At $t=N$ this calculation continues the shorter *law* one
step. It makes no assertion about optimal laws at the two horizons
being equal.

With $t=j+b$ put

$$
 B_{j,b}=h_{t-1,j}-h_{t-1,j-1},\qquad
 L_{j,b}=h_{t-1,j}-h_{t,j}.
$$

Thus $0\le L\le B$. The second path is independent of the first.
At $(j,b)$ move to $(j+1,b)$ with probability $\beta=L/B$ and
to $(j,b+1)$ otherwise. Use zero for the probability when $B=0$.
Stop the path when it leaves the rectangle $[1,k]\times[1,M]$.
The chance of visiting $(j,b)$ is $B_{j,b}$. The initial mass is $B_{1,1}=1$.
At every other vertex

$$
 B_{j,b}=L_{j-1,b}+B_{j,b-1}-L_{j,b-1}
$$

with each missing incoming term treated as zero. This follows by
subtraction, including on the axes where the time increments are
zero or one. Thus $\pi_s B_{j,b}$ is exactly a meeting probability.

## What a meeting costs

For $0\le d\le1$ write $w=M d^{M-1}$ and $z=(M-1)d^M$.
Define

$$
 D_b(p,\beta)=
 \min_{0\le d\le1}
 \left[(b-w)p(1-\beta)+(1-b+z)(1-p)\beta\right].
$$

If $A=p(1-\beta)$ and $E=(1-p)\beta$, a minimizer is $d=A/E$
when $A<E$, and $d=1$ otherwise. The derivative on the open
interval is $M(M-1)d^{M-2}(Ed-A)$. Equivalently,

$$
 D_b(p,\beta)=
 \begin{cases}
 bA-(b-1)E-E(A/E)^M,&A<E,\\
 -(M-b)(A-E),&A\ge E.
 \end{cases}
$$

**Comparison theorem.** For the normalized law, with $P_{n,k}$ the
expected sum of its best $k$ actual observations,

$$
 M(V_{n,k}-r P_{n,k})\ \ge\
 C-\sum_s\pi_s B_{j,b}D_b(p_s,\beta_{j,b}).
$$

The sum is over interior visits only. The longer policy is fixed
before the shorter law is chosen. The minimizing $d$ can depend on
the law, the state and the node.

**Proof.** Use $J(q)$ for the integrated upper quantile of the
shorter law. At an interior visit of the longer policy the label has mean $p=p_s$. As in
Section 3 of the paper, let $P$ denote that label, take an independent
$X$ with distribution $\operatorname{Beta}(M-1,1)$ and put
$W=P+(1-P)X$. Over all live visits the weighted sum of
$\mathbb E[W J(P/W)]$ equals $rP_{n,k}$. This identity uses
the pooled measure, so it need not hold at an individual node.

Separate the events $X\le d$ and $X>d$. On them the integrals of
$(MP,M(W-P))$ are $(pw,(1-p)z)$ and
$(p(M-w),(1-p)(M-1-z))$. Concavity of $J$ bounds each reward
by the total mass times $J$ of its take fraction. A zero mass
contributes zero. Apply the Bellman inequality with $t-1$ draws
to the first pair of masses and with $t$ draws to the second.
Define

$$
 R_{j,b}(y)=M V_{j+b,j}-y h_{j+b,j}.
$$

For $j=0$ put $R_{0,b}=0$. Addition gives

$$
 M\mathbb E[W J(P/W)] +
 p R_{j-1,b}(w)+(1-p)R_{j,b-1}(z)
 \le R_{j,b}\big(pw+(1-p)(1+z)\big).
$$

Replace the argument of each $R$ by the number of passes at that
vertex. Because $R$ is affine in its argument, the exact extra
term on the right is

$$
 (b-w)p(h_{t,j}-h_{t-1,j-1})+
 (1-b+z)(1-p)(h_{t-1,j}-h_{t,j}).
$$

This is $B_{j,b}$ times the expression minimized above.
The replacement of the arguments is an identity about Bellman
values. Treating these freely chosen arguments as unrelated
conditional probabilities in a simulation would be unjustified.

The common reference values now cancel between parents and
children after taking expectations. At a forced suffix of length
$j$, the reference is $M j$. Its target is at most
$M j-\sum_{\rm forced}\mathbb E(1-P)$ because $J\le1$.
These savings sum to $C$. The root reference is $M V_{n,k}$.
This proves the comparison. All terms are integrable because
the law has finite mean. The argument permits atoms and unbounded
support. In an arbitrary scale both $B$ and $L$ have units of
reward, and the term $C$ is multiplied by the mean.

## The exact bound when only the path constraints are used

The next calculation deliberately forgets how the shorter law
produced the second path. Allow all transition probabilities
$\beta_{j,b}$ on this grid. For clarity take the Markov version
of the calibrated longer policy, with probability $p$ at $(j,b)$
and total visit weight $\pi$. Put $S=\pi p$ and $Q=\pi(1-p)$
at this vertex.

Set $U_{k+1,b}=U_{j,M+1}=0$. Work from larger coordinates to
smaller ones. With $u=U_{j,b+1}$ and $v=U_{j+1,b}$ set

$$
 U_{j,b}=\min_{0\le d\le1}
 \max\{u+(b-w)S,\ v+(1-b+z)Q\}.
$$

Then $U_{1,1}$ is the maximum of the meeting sum over all such
second paths. No assertion that this maximum comes from a law
is needed. To prove the formula, first choose $\beta$ at the
vertex. The best future value plus the local term is the minimum
over $d$ of the $(1-\beta,\beta)$ weighted average of the two
displayed entries. The first entry decreases and the second
increases. If one dominates throughout, put all weight on it.
Otherwise at a crossing $d_*$ use
$\beta=S/(S+Qd_*)$. This makes $d_*$ a minimizer by the derivative
test above, and the two entries agree there. Zero visit weights
give just $\max(u,v)$. Backward induction proves the assertion.

The cost of the original deletion is an upper bound on $U_{1,1}$.
To see this, take any second path and define $h_{t,j}$ as the
cumulative probability that the forward particle has rank at
most $j$ on the diagonal of total $t+1$. Extend the path through the diagonal of total $N+1$
to define the final increment $h_{N,j}$. Once a path leaves the
rectangle it cannot return, so the extension does not change any
meeting probability. This gives the same difference and
flux identities and $0\le h\le1$. At every history evaluate the
minimum in $D_b$ at the split used by deletion, allowing different
histories at one vertex. Write $x=y-b$, where $y$ is the incoming
deletion state. The resulting local contribution is at most

$$
 p(w-b)h_{t-1,j-1}+(1-p)(z-b+1)h_{t-1,j}-x h_{t,j}
$$

since $y\le pw+(1-p)(1+z)$ even at clipping. Summing cancels the
internal terms. The root has $x=0$. Exhaustion contributes zero
and a forced suffix contributes $y$. This proves the upper bound.

## What is checked and what remains

* [Interlacing and the forward flow](anc/Comparison/EncounterBirth.lean)
  follow from the integral Bellman equation.
* [The signed comparison](anc/Comparison/Encounter.lean) works on the
  full history tree. [The local minimum](anc/Comparison/EncounterMin.lean)
  is proved algebraically and the minimizing choices preserve the
  pooled label functional.
* [The implication for both infima](anc/Comparison/EncounterGoal.lean)
  allows different independent private seeds. A uniform nonnegative
  saving $z$ in units of the mean gives an improvement of at least
  $z/(Mn)$. Zero suffices for weak monotonicity.
  A common $z>0$ gives strictness. A common $z>D/400$ with
  $D=\sqrt{kM/N}$ gives the requested numerical improvement.
  The case $M=1$ is treated separately in Section 4 of the paper.
* The last section's optimization over all forward paths is a
  mathematical deduction. Its recurrence and the estimate needed
  on the whole parameter range are separate from the listed Lean
  statements. No numerical evidence for this recurrence is assumed
  by those statements.
