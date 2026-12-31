# How four budget choices can control a whole rectangle

A decision has two consequences. Taking the offer spends a place,
and passing spends one allowed pass. The costs of these two actions
can move in opposite directions. The [two-path argument](paths.md)
keeps both signs. Here we give an exact test for when a pair of
linear bounds pays for their combined cost.

This is a sufficient method for proving monotonicity. The test
itself is formalized. Finding functions that pass it on all the
remaining ranges is an open step in this approach. The
[computer-assisted paper](comparison.pdf) uses different estimates.

## The best linear bounds

Write $K$ for the initial number of selections and $M\ge2$ for the
initial number of passes. At a decision with $b$ passes still
available, let $y$ be the increase in the shorter game's optimal
expected reward from one extra draw, in units of the mean reward.
Write $x$ and $z$ for the corresponding increases after a take and
after a pass. Then $0\le x\le y\le z\le1$. If the chance of taking
is $p$, the two weighted changes are

$$
 A=p(y-x),\qquad B=(1-p)(z-y).
$$

In this note $b$ counts the pass about to be spent, so it corresponds
to `b+1` in the Lean statements. The exact local term is

$$
 D=\min_{0\le d\le1}
 \{(b-Md^{M-1})A+((M-1)d^M-b+1)B\}.
$$

**Test.** Fix $s>0$. Then $sD\le uA-vB$ for all nonnegative
$A,B$ if and only if

$$
 s(b-M)\le u,\qquad
 s(1-b(1-q)-q^M)\le qu-v\quad(0\le q\le1).
$$

**Proof.** If $A\ge B$, use $d=1$. The minimum is
$(b-M)(A-B)$. Its bound follows by adding the first inequality
times $A-B$ and the second at $q=1$ times $B$. If $A<B$, the
minimizer is $q=A/B$ and the second inequality gives the assertion
after multiplication by $B$. The choices $(A,B)=(1,0)$ and
$(q,1)$ prove necessity. See [Slope](anc/Comparison/Slope.lean).

## A common test for many pass budgets

Put $t=b/M$, $\delta=1/M$ and $X=M(1-q)$. For a positive integer
$L\le M$ define $g_L(X)=(1-X/L)_+^L$. The following conditions suffice.

$$
 s(t-1)\le\delta u,\qquad
 s(1-tX-g_L(X))\le u-\delta Xu-v\quad(X\ge0).
 \tag{1}
$$

Indeed $g_L(X)\le g_M(X)$. For one step from $L$ to $L+1$,
the arithmetic mean of $L$ copies of $1-X/L$ and a single $1$
is $1-X/(L+1)$. Apply the arithmetic-geometric mean inequality
when the copies are positive. Otherwise the lower bound is zero.

There is a short test even for a very large exponent. Choose $a\ge0$.
On $[0,L]$ replace $g_L$ by its lower bound
$(L-X)a^{L-1}-(L-1)a^L$, the tangent to the power function at $a$.
Check the resulting inequality at $0$ and $L$. It is affine in
$X$ between them. For $X\ge L$ it suffices that $st-\delta u\ge0$,
since the tangent at $L$ was nonpositive and $g_L$ is zero there.
The edge inequality on the left in (1) is still required.
See [GeomLevels](anc/Comparison/GeomLevels.lean).

## The amount charged at a decision

Use the same function $W$ of the extra draw's value at all four
corners of a rectangle, and likewise the same function $H$. They
can change with time. At each parent value $y$, choose $u,v$ that
pass (1). Require, for every $0\le x\le y\le z\le1$ and $\lambda\ge0$,

$$
 \lambda K[W(x)-W(y)+u(y-x)]
 +M[W(z)-W(y)+v(y-z)]\le H(z)+\mu\lambda^{j+1}.
 \tag{2}
$$

Here $j$ is a nonnegative integer. Write $W_b$ for this step's
function and suppose $H(z)\le M(W_b(z)-W_{b-1}(z))$.
Use $\lambda=Mp/(K(1-p))$ at an interior decision. Multiply (2)
by $(1-p)/M$ and apply the test. This gives

$$
 sD+pW_b(x)+(1-p)W_{b-1}(z)
 \le W_b(y)+(1-p)\mu\lambda^{j+1}/M.
$$

After summing over the tree, every intermediate value of $W$
cancels. Impose $W_b(0)\ge0$ and $W_0(1)\ge0$ at the two ways to
stop. The root value plus the total expected charge then bounds
$s$ times the signed cost. If that sum is at most $s(C-h)$ with
$h\ge0$, the two worst guarantees differ by at least
$h/(M(K+M-1))$. Here $C=K(1-v_{K,K+M})$. The argument works with
separate independent seeds. See
[JointBill](anc/Comparison/JointBill.lean).

## Why four corners suffice for the local tests

Suppose $K$ is the weighted average of $K_0,K_1$ with weights
$p_0,p_1$, and $M$ is the weighted average of $M_0,M_1$ with weights
$q_0,q_1$. For each $t,y$ use a take coefficient $u_i$ depending
only on $K_i$ and a pass coefficient $v_l$ depending only on $M_l$.
The scale $s_{il}$ and price $\mu_{il}$ may depend on both.
Set $r_i=p_iK_i/K$ and $a_l=q_lM_l/M$. Then use

$$
 u=\sum_i r_i u_i,\quad v=\sum_l a_l v_l,\quad
 s=\sum_{i,l}r_i a_l s_{il},\quad
 \mu=\sum_{i,l}p_iq_l\mu_{il}.
$$

For (2) average the four inequalities with weights $p_iq_l$.
For (1) use weights $r_i a_l$. The identities
$\sum_l a_l/M_l=1/M$ and
$\sum_{i,l}r_i a_l u_i/M_l=u/M$ give exactly the required products.
Thus no interior budget needs its own choice of slopes. The bound
on the total expected charge and root value still needs proof
throughout the rectangle. See [PanelCost](anc/Comparison/PanelCost.lean)
and [JointBill](anc/Comparison/JointBill.lean).

## Including arbitrarily many passes

Fix $P\ge L$. Check (1) and (2) at $M=P$. Keep $u$ and also
check (1) at $\delta=0$ with a coefficient $v_\infty$ satisfying

$$
 W(z)\le W(y)+v_\infty(z-y)\qquad(y\le z\le1).
$$

For any $M\ge P$ put
$v=(P/M)v_P+(1-P/M)v_\infty$. This gives (1) by averaging.
In (2) the extra term is
$(M-P)[W(z)-W(y)-v_\infty(z-y)]\le0$.
See [AllLater](anc/Comparison/AllLater.lean).

The actual times $b/M$ depend on the budget. At fixed scale, (1),
(2) and the last supporting line are affine in $t,W,H,u,v,v_\infty$.
Thus their validity at two ends of a time interval implies validity
for linear interpolation. A pass can cross several such intervals.
To handle this, find an increasing (in the weak sense) nonnegative
function $R$ satisfying

$$
 W(t,z)-W(r,z)\ge(t-r)[H(t,z)-R(t)+R(r)]\qquad(0\le r\le t\le1).
$$

For a continuous broken line with $H$ the slope on each interval,
$R$ can accumulate upper bounds on upward slope changes for all $z$
with a consistent convention at the knots. Take $t-r=1/M$. Adding
$R(t)/P$ to $W(t,\cdot)$ covers the possible shortfall, since
$M/P\ge1$. This addition cancels from (2) and is counted at the root.
The first interval can use $W(t,z)=ctz$ when $0\le c\le Ps$,
$\mu\ge0$ and $\lambda Ks\le c+\mu\lambda^{j+1}$ for $\lambda\ge0$.
See [LineStart](anc/Comparison/LineStart.lean) and
[Timeline](anc/Comparison/Timeline.lean).
