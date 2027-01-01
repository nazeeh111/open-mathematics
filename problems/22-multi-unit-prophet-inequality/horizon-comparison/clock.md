# One random clock for many pass budgets

The comparison in [Two paths](paths.md) puts a signed cost on
each decision. Here is a way to control the sum. We can discard
all the decisions at which the expected marginal value goes down,
provided we keep a lower value as a witness. On the remaining
decisions we can randomize time. This replaces a rounding allowance
by an exact inequality.

The method gives a **conditional** proof. A table of functions
still has to satisfy the inequalities below. This note does not
assert that such tables have been checked over all parameters.

## The sign of a change

Let $K$ be the number of selections and $M\ge2$ the number of
passes allowed in the longer game. Its length is $N=K+M$.
At a decision with $b$ passes left, write $p$ for its take
probability and put $\eta=1-p$. Work at an interior decision, so
$0<p<1$. Continue the shorter law by one draw as in the two-path
comparison. Write $y$ for the increase in the optimal expected
reward obtained by adding one draw, in units of the mean reward.
The two successor values are $x$ after a take and $z$ after a pass,
with $0\le x\le y\le z\le1$.

Put $A=p(y-x)$ and $E=\eta(z-y)$. The local cost at split $d$ is

$$
 L_b(x,y,z;d)=(b-Md^{M-1})A+(1-b+(M-1)d^M)E.
$$

The comparison uses the minimum over $0\le d\le1$. Notice that
$E-A=px+\eta z-y$. In particular, **if the mean increases, the
cost decreases with the number of passes left**. At a fixed $d$
it is affine in that number. This is the reason to separate the
two signs.

## Retaining a lower witness

For a nonnegative function $f(p)$ let the total charge be the
expected sum of $f(p)$ at interior visits. Write $V_b$ for a
concave function on $[0,1]$. Suppose $V_b$ is nondecreasing in
$b$ at each argument and $V_b(0),V_0(1)\ge0$. Require

$$
 L_b(x,y,z;d)+pV_b(x)+\eta V_{b-1}(z)\le V_b(y)+f(p) \tag{1}
$$

for some $d\in[0,1]$ only when $px+\eta z>y$.

**Claim.** The sum of the signed costs, with the probabilities of
visiting the nodes, is at most $\sup V_M$ plus the total charge.

**Proof.** Induct up the tree. In addition to the charge, use
an upper bound of the form

$$
 V_b(u)-(M-b)(y-u),\qquad 0\le u\le y.
$$

This is an existence assertion about one witness $u$ for the
given subtree. At an exhausted budget take $u=y$. At an interior
node let $a\le x$ and $c\le z$ be the children's witnesses.
Replace the two true successor values by $a,c$ in the local cost
and use $V_b(a),V_{b-1}(c)$ for the subtrees. This is an upper
bound. Indeed, the increase in the resulting expression is

$$
 p(M-Md^{M-1})(x-a)+
 \eta(M-(M-1)d^M)(z-c)\ge0.
$$

Write $w=pa+\eta c$. If $w\le y$, use $d=1$. The local cost
at the two witnesses is $-(M-b)(y-w)$. The two continuation
values average to at most $V_b(w)$ by monotonicity and concavity.
Thus $u=w$ works. If $w>y$, then $a\le y<c$. Apply (1) to
$a,y,c$ and use $u=y$. At the root $b=M$, the linear term
vanishes. This proves the claim.

The proof permits each node to retain its own history. It
does not replace a conditional probability by a different one
in a simulated policy. See [Lift](anc/Comparison/Lift.lean) and
[Rising](anc/Comparison/Rising.lean).

## A finite random clock

Fix nodes $t_0=1\ge t_1\ge\cdots\ge t_n=0$ and
$h_i=t_i-t_{i+1}$. Define an averaging operator $R$ on functions
of the node index by

$$
 (RF)_0=F_0,\qquad
 (RF)_{i+1}=\frac{(RF)_i+Mh_i F_{i+1}}{1+Mh_i}.
$$

From node $i+1$ the clock stops there with probability
$Mh_i/(1+Mh_i)$ and otherwise tries the next node $i$.
It always stops by node zero. This explains why the operator
preserves constants and inequalities. It is just a finite sum,
including when some time intervals have zero length.

Suppose $H_0\le0$ and $h_i H_{i+1}\le W_i-W_{i+1}$.
Substitute the two recursions and induct on $i$ to obtain

$$
 RH\le M(RW-W).
$$

Two consequences are

$$
 R^b H\le M(R^b W-R^{b-1} W),\qquad
 M[(R^b t)_n-t_n]\le b. \tag{2}
$$

For the first, apply $R^{b-1}$ when $b\ge1$. For the second,
use $W=-t$, $H=-1$ in the first inequality and add the results.
See [GeometricTime](anc/Comparison/GeometricTime.lean).

At each $t_i$ use functions $W_i,H_i$ of the marginal value.
Assume $W_i$ is concave with $W_i(0)\ge0$,
$W_n(1)\ge0$, $W_i\le B$ and $H_i\ge0$. Require the hypotheses
of (2) at each argument. For $px+\eta z>y$, take
$d=A/E$, which belongs to $[0,1)$ and is independent of $i$.
At all time nodes require the following inequality with that
same split. The formula for $L$ extends to real subscripts.

$$
 L_{Mt_i}(x,y,z;d)+pW_i(x)+\eta W_i(z)
 \le W_i(y)+\frac{\eta}{M}H_i(z)+f(p). \tag{3}
$$

Set $V_b(y)=(R^b W(y))_n$. These functions are concave and satisfy
the two required boundary conditions. They are nondecreasing in
$b$ by (2) and $H_i\ge0$. Average (3) by $R^b$ at the start of
the clock. The first inequality of (2) pays for the change from
$V_b(z)$ to $V_{b-1}(z)$. The second gives $M(R^b t)_n\le b$.
Since the cost is affine and decreasing in its subscript, replacing
the averaged cost by $L_b$ can only reduce the left side. This gives
(1). In particular $\sup V_M\le B$.
See [FlowTime](anc/Comparison/FlowTime.lean).

### Starting at one pass

It can be easier to start at $t_n=1/M$. Put $V_0=0$ and
$V_b=(R^{b-1}W)_n$ for $b\ge1$. The same proof works from
$b=2$ on, since $M(R^{b-1}t)_n\le1+(b-1)$. At $b=1$ use
$W_n(y)=Dy$, $D\ge0$, and suppose $p\le\eta D+f(p)$.
For $d=0$ the left side of (1) is $p(y-x)+pDx$. Use
$py\le\eta Dy+f(p)$ and $x\le y$ to finish.
See [LateStart](anc/Comparison/LateStart.lean).

At $t_0=1$ one may put $W_0=B$ and $H_0=0$. For an increasing
mean the minimum of $L_M$ is at most its value at $d=1$, which
is zero. A second node at time one can then have any admissible
profile below $B$. The zero length of the intervening interval
makes its slope test automatic.

## What a table must prove

Set $s>0$, $\mu\ge0$, choose an integer $j\ge0$ and put

$$
 \lambda=\frac{Mp}{K(1-p)},\qquad
 f(p)=\frac{1-p}{Ms}\,\mu\lambda^{j+1}.
$$

For profiles in units of $s$ write $U=sW$ and $F=sH$. For
$1\le L\le M$ and $g_L(X)=(1-X/L)_+^L$, find $u,v$ for each
$t,y$ satisfying

$$
 s(1-tX-g_L(X))\le u-\frac{X}{M}u-v
 \qquad(X\ge0).
$$

Together with this require, for all $x\le y\le z$ in the unit
interval and every $\lambda\ge0$,

$$
 \lambda K[U(x)-U(y)+u(y-x)]
 +M[U(z)-U(y)+v(y-z)]\le F(z)+\mu\lambda^{j+1}.
$$

Use $X=M(1-d)$ and $d=A/E$. The first inequality times $E$ bounds
$sL_{Mt}$ by $uA-vE$ because $g_L(X)\le d^M$. Multiply the second
by $\eta/M$ and combine to obtain (3). This drops the separate
inequality $s(Mt-M)\le u$ in [the two-sided test](rectangles.md).
See [OneSide](anc/Comparison/OneSide.lean) and
[Frame](anc/Comparison/Frame.lean).

### Quadratic interpolation without a rounding allowance

A single interval $[r,t]$ may be described by three functions
$U,V,W$ and two functions $F,G$ in the same units. Use the three
pairs $(U,F),(V,(F+G)/2),(W,G)$ at $r,(r+t)/2,t$. Assume each
satisfies the local conditions and has first function at most $B$.
The middle pair consists of control coefficients. The actual
midpoint of the quadratic curve is $(U+2V+W)/4$.
Require

$$
 (t-r)F\le2(V-U),\qquad (t-r)G\le2(W-V),\qquad
 2V-U-W\le A
$$

pointwise with some finite $A\ge0$.

Every convex combination of local tests is valid since the local
split $d$ is the same. For a single forward step from $r$ to $t$,
$(t-r)F\le W-U+A$. Raising all later function values by $A$
covers this error. Adding a constant cancels from (3). Bisect
the interval by replacing the middle control on the first half by
$(U+V)/2$, on the second half by $(V+W)/2$, and using the actual
midpoint as their common endpoint. Direct substitution gives
$A/4$ as a bound for each half. After $l$ bisections the total
error is at most $A/2^l$. Thus the test works with an arbitrarily
small increase in $B$. This argument is finite for every prescribed
tolerance. It uses no convergence theorem about the optimizers.
See [Traverse](anc/Comparison/Traverse.lean) and
[HalfTime](anc/Comparison/HalfTime.lean).

## Return to the two guarantees

The [last step](anc/Comparison/FromClock.lean) allows a straight
initial segment $W(t,y)=Cty/s$ with $C\ge0$, $C\le Ms$ and
$\lambda Ks\le C+\mu\lambda^{j+1}$ for every $\lambda\ge0$.
It connects the clock to the calibrated tree and the
[stopped loss bound](../stopped-moment/moment.pdf).

Let $C_0=K(1-v_{K,N})$ and let $P$ be an upper bound on the total
expected charge for that tree. If $B+P<C_0-h$ with $h\ge0$,
choose the accumulated subdivision error smaller than half the
strict slack. The remaining slack gives a uniform saving larger
than $h$. The signed comparison gives

$$
 v_{K,N-1}-v_{K,N}>\frac{h}{M(N-1)}.
$$

The two infima admit separate private random seeds. The proof
uses a longer calibrated tree and applies uniformly to every
shorter law. Taking $h=0$ suffices for strict decrease. A [weak
bound](anc/Comparison/NoSlack.lean) $B+P\le C_0$ also suffices for
weak decrease. Keep the minimizing split fixed for each shorter law
and take the limit of the cost inequalities before dividing. For the stronger claim use
$h=\sqrt{KM/N}/400$. A proof for every pair still requires the
local bounds, the size of the functions and the charge estimate
on that range.

## Two refinements of the clock

There is a useful test at one pass that works for a nonlinear
initial profile. At $t=1/M$, suppose (3) holds and $H(z)\le M W(z)$
throughout the interval. Then (3) implies

$$
 L_1(x,y,z;d)+p W(x)\le W(y)+f(p).
$$

Indeed the pass contribution on the right of (3) is bounded above
by the one on its left. This is precisely (1) with $V_0=0$.
Nonnegativity of $H$ also gives $W\ge0$ at this time.
[FirstFrame](anc/Comparison/FirstFrame.lean) proves the statement
and includes it in the averaging argument.

For a straight initial segment in the units $U(t,y)=Cty$ and
$F(t,y)=Cy$, it therefore suffices to check $0\le C\le Ms$ and

$$
 \lambda K(s-C/M)\le C+\mu\lambda^{j+1}.
$$

Choose $v=C(t-1/M)$ and $u=s+v$. Then $u\le sMt$ for $t\ge1/M$.
This proves the direction test by $g_L\ge0$. The take term of the
price inequality is $\lambda K(s-C/M)(y-x)$, the pass term is
$C(z-y)$, and their sum is bounded by $Cz+\mu\lambda^{j+1}$.
See [EarlyFrame](anc/Comparison/EarlyFrame.lean) and the
[application](anc/Comparison/OpenBound.lean).

For example, $s=1+\rho/M$ with $0\le\rho\le C$ keeps $s-C/M\le1$.
When $2\rho\ge K$, squaring shows
$s\sqrt{KM/(K+M)}\ge\sqrt K$. The same two direction checks at
$P$ and at infinity combine as before because this $s$ is affine
in $1/M$. See [MovingScale](anc/Comparison/MovingScale.lean).

There is also a consequence in the opposite direction for the
pass budget. Keep the price function fixed and take an increasing
mean. With $d=A/E$ the minimum cost is
$b(A-E)+E(1-d^M)$. At fixed $b$ it cannot increase if $M$ goes
down. Thus functions satisfying (1) for $M$ still work with any
smaller total pass budget of at least two. Use the functions up
to that budget. Their top value is no larger by monotonicity.
The charge must be accounted for under the new calibrated policy.
[ShorterBudget](anc/Comparison/ShorterBudget.lean) proves this
implication for the original infima.
