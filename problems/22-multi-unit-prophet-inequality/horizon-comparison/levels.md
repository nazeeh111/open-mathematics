# A test on the value of one more offer

The [two paths](paths.md) let us express the comparison as a sum of
signed terms. Here is a way to bound that sum on a fixed interval.
The variable measures the increase in the optimal expected reward when
one extra offer is available. Divide this increase by the mean reward
of one offer. It lies between zero and one, regardless of the size of
the largest possible offer.

## Three ordered numbers

At a node with $j$ places and $b+1$ passes, let $y$ be the normalized
increase just described. Let $x$ be the corresponding number after a
take and $z$ the number after a pass. By interlacing,

$$
 0\le x\le y\le z\le1.
$$

Write $M$ for the original pass budget and $p$ for the take probability.
For $0\le d\le1$ put $w=M d^{M-1}$ and $v=(M-1)d^M$. The signed
contribution at this step is at most

$$
 p(b+1-w)(y-x)+(1-p)(v-b)(z-y).
$$

The comparison permits choosing $d$ after seeing $x,y,z$. This is
an inequality for values. Implementing such a choice as an actual
skip probability would require a separate consistency argument.

For a charge $f(p)$ at this step, seek functions $U_{j,b}$ on $[0,1]$.
Require $U_{0,b}(0)\ge0$ and $U_{j,0}(1)\ge0$ for $j>0$. Suppose
for each step we can choose $d$ so that

$$
 \begin{aligned}
 &p\big[U_{j-1,b+1}(x)+(b+1-w)(y-x)\big]\\
 &\qquad+(1-p)\big[U_{j,b}(z)+(v-b)(z-y)\big]
 \le U_{j,b+1}(y)+f(p).
 \end{aligned}
$$

Then the signed sum is at most $U_{K,M}$ evaluated at the root
plus the expected sum of these charges. This follows by induction
on the actual decision histories. If that bound is at most
$K(1-r)-s$ for every root level, the shorter guarantee exceeds or
equals the longer guarantee plus $s/(M(K+M-1))$ for $s\ge0$.
[Increment](anc/Comparison/Increment.lean) proves this transfer
including the cases of zero or full marginal value. The charge may
have either sign.

## A reduction when the functions only depend on the passes

Suppose the charge is nonnegative. For each $b$ use the smaller of
$by$ and a proposed value $V_b(y)$. When the parent uses the linear
bound $(b+1)y$, set $d=0$. The two linear bounds on the children
give at most $p(b+1)y+(1-p)by\le (b+1)y$. Thus it suffices to test
the other part of the profile. At a given $y$ a test can use one
upper line on $[0,y]$ for the selection child and another on $[y,1]$
for the pass child.

Here is an algebraic way to certify such a line. Suppose on the
relevant side of $y$ we have

$$
 H=J+K_0(x-y)/3>0,\qquad
 (x-y)^2\le 2H\,[V(y)+l(x-y)-V(x)] .
$$

Then for every real $t$,

$$
 V(x)\le V(y)+(l+t+K_0t^2/6)(x-y)+Jt^2/2.
$$

Multiply by $2H$ and use $(x-y+Ht)^2\ge0$. The local step thus
reduces to controlling two slopes and the weighted sum of two
squares. [PriceLevels](anc/Comparison/PriceLevels.lean) proves
this square completion and the implication for the step.

One source of the hypothesis is a twice continuously differentiable,
strictly concave $V$ with $-V''>0$. Bound its reciprocal curvature
$R(x)=1/(-V''(x))$ above on the relevant interval by a positive
affine function $J+K_0(x-y)$, and put $l=V'(y)$. For concave $R$
and interior $y$, use $J=R(y)$ and any supporting slope at $y$.
At an endpoint there may be no finite supporting slope.
Taking $J=\max R$ and $K_0=0$ always works on a compact interval.
Indeed, Taylor's formula with integral
remainder averages $1/R(y+u(x-y))$ against the density $2(1-u)$
on $[0,1]$. Jensen bounds this average below by
$1/(J(y)+K_0(x-y)/3)$ since the mean of $u$ is $1/3$.
This last sufficient condition is a calculus observation.
The kernel theorem uses the stated algebraic hypothesis.

The method leaves the construction of the functions and the
estimate at the root open in general. Neither of these arguments
asserts a universal numerical bound.
