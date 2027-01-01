# What a larger selection budget tells us

A rule playing the longer game can be chosen so that, with the same
number of passes left, it takes an offer at least as often when it has
more places. This makes a whole group of decisions pay for a single
comparison. The result below gives a sufficient test on functions of
one probability. Finding functions that pass the test cheaply enough
for every pair of budgets is open.

## The order of the decisions

Use the calibrated rule of [Proposition 2.1](comparison.pdf). The argument
uses its optimal Bellman table for the extremal concave reward function
$f$. That function can have a positive value at zero. An ordinary
worst-case law need not exist.

Write $D(t,j)$ for the table and $a(t,j)=D(t,j+1)-D(t,j)$ for the
value of one more place. At a state with $i+1$ places and $b+1$ passes,
the selection probability maximizes

$$
 f(q)-q\,a(i+b+1,i).
$$

Indeed every label at a reached state is a maximizer almost surely.
One can see this by adding the nonnegative Bellman errors along the
tree. Their weighted sum is zero at the root. The interior rates lie
strictly between zero and one, so both successors receive positive mass.
Concavity then makes the mean label a maximizer too.

For $0\le j<t$ the [interlacing inequalities](anc/Comparison/Diagonal.lean)
are

$$
 a(t+1,j+1)<a(t,j)\le a(t+1,j).
$$

For the first inequality use the action maximizing $D(t+1,j+2)$
also at $(t+1,j+1)$. It can be chosen with probability $q<1$ since
$f$ reaches its maximum before one. The difference is bounded above
by $q a(t,j)+(1-q)a(t,j+1)$. For the second use the action at
$(t+1,j)$ also at $(t+1,j+1)$. At $j=0$ the second inequality is
monotonicity of the value with one place. This proves the inequalities
inductively since they imply strict decrease of $a(t,j)$ in $j$
up to $a(t,t)=0$. For the last place, a rule with $t-1$ places cannot earn $t f(1)$.
An action $q=0$ loses immediately since $f(0)<f(1)$. An action
$q>0$ leaves too few places on the take branch, where induction
applies. The one-draw case follows from $f(1)>0$.

Thus the price decreases strictly with $i$ at fixed $b$. Adding the
two maximizing inequalities at two prices orders their maximizing
probabilities in the opposite direction. This
[orders the means](anc/Comparison/ContactOrder.lean) even when an
action is not unique. We can [use one rate](anc/Comparison/OrderedPolicy.lean)
$p_{i,b}$ at every history reaching this state. The probability of a
simulated pass still being due may depend on the entire history.

## How much of a column can be used?

Write $K,M$ for the initial numbers of places and passes, with $M\ge2$.
At the pass made with $b+1$ passes left, let $Y_{i,b}$ be the chance
that at least $i+1$ places remain. Continue recording passes after all
places have been filled. Put $Y_{K,b}=0$ and $Y_{i,M}=1$ for $i<K$.
At an interior state write $Y=Y_{i,b}$ and put

$$
 S=Y_{i,b+1}-Y,\qquad Q=Y-Y_{i+1,b}.
$$

These are the unconditional probabilities of taking and passing there.
In particular $S(1-p)=Qp$ for $p=p_{i,b}$. The [flow proof](anc/Comparison/Race.lean)
uses only the boundary values and this recursion.

Charge $(1-p)F(p)$ on a visit for some nonnegative nondecreasing $F$.
Keep in reserve all expected charges in the rectangle above and to the
right of the state,

$$
 R_{i,b}=\sum_{l=i}^{K-1}\sum_{t=b}^{M-1} Q_{l,t} F(p_{l,t}).
$$

Raising $i$ by one releases at least $Q F(p)$. Raising $b$ by one
releases **at least $Y F(p)$**, since every rate in that part of the
column is at least $p$ and the $Q_{l,b}$ there sum to $Y$.
[These two bounds](anc/Comparison/RaceCredit.lean) use the same reserve.
Each move removes its slice exactly once.

## A sufficient test

Choose functions $V_b$ on $[0,1]$ with $V_b(0)\ge0$ for $b<M$,
$V_M(1)\ge0$ and $V_0\le L$. Write $A=V_b$ and $B=V_{b+1}$.
For every $p\in(0,1)$, $S,Q\ge0$ and $Q\le Y\le Y+S\le1$
satisfying $S(1-p)=Qp$, require a **common** $d\in[0,1]$ such that

$$
\begin{aligned}
 B(Y+S)+S(b+1-Md^{M-1})&\le A(Y)+Y F(p),\\
 A(Y-Q)+Q((M-1)d^M-b)&\le A(Y)+Q F(p).
\end{aligned}
$$

Then the [sum over meetings](paths.md) for every shorter law of
mean one is bounded by

$$
 L+\sum_{i,b} Q_{i,b} F(p_{i,b}).
$$

To see this, use $U_{i,b}=V_b(Y_{i,b})+R_{i,b}$ in the two-path
comparison. The first line bounds the local cost of a move in $b$
by the drop in $U$ and the second does the same for a move in $i$.
Weighting by the probabilities of the two moves bounds the minimized
meeting cost. The drops telescope from $(0,0)$ to a nonnegative
boundary. The formal proof uses [summation by parts](anc/Comparison/RaceSum.lean)
and the [increments of the shorter Bellman table](anc/Comparison/RaceMeeting.lean).

If the displayed bound is below $K(1-v_{K,K+M})-s$ for $s\ge0$, the
drop in the independently optimized guarantees exceeds $s/[M(K+M-1)]$.
For this one ordered policy choose a positive $\varepsilon$ smaller than
the strict slack. Apply [Test.pay](anc/Comparison/RaceBound.lean) with
saving $s+\varepsilon$. This margin is common to every shorter law.
The related theorem `Test.gap` assumes the strict budget for every
calibration. Both allow different private seeds. The rate order alone
gives no numerical bound on $L$.

## Checking an entire interval in time

The common split exists exactly when

$$
\begin{aligned}
 B(Y+S)-A(Y)+S(b+1-M)&\le Y F(p),\\
 xQ[B(Y+S)-A(Y)]+S[A(Y-Q)-A(Y)]
 +SQ[(b+1)x-b-x^M]&\le Q(xY+S)F(p)
\end{aligned}
$$

for all $x\in[0,1]$. Necessity follows from
$Mxd^{M-1}\le (M-1)d^M+x^M$. For sufficiency choose the smallest
$d$ satisfying the first split inequality. If $S,Q>0$, the endpoint
bound makes this possible and setting $x=d$ proves the second split
inequality, including $d=0$. Otherwise $S=Q=0$ and the endpoint bound
suffices. See [the equivalence](anc/Comparison/RaceLine.lean).

These tests are affine in $(b,A,B)$ for fixed remaining inputs.
Interpolate $V$ linearly in real time between knots at least one unit
apart. On each interval test only the step starting at the left end
and the step ending at the right end. Every interior step is a convex
combination of those two. A step crossing a knot is a convex combination
of the steps ending and starting there, with weights given by its
lengths on the two sides. [This interpolation](anc/Comparison/RaceTime.lean)
has no rounding error. [Three supporting lines](anc/Comparison/RaceSupport.lean)
give another sufficient local test. Neither result provides the missing
uniform estimate.
