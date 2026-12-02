# Testing the unique one-rejection adversary at the next horizon

Fix a short horizon $n\ge2$ and capacity $k=n-1$. The following construction recovers its compact worst-case law from the [one-rejection decision recurrence](../recurrence.md). It gives a scalar-input test of whether the same pair witnesses a decrease at horizon $n+1$. The optimized comparison on this diagonal was proved earlier using different laws.

Let $r=\operatorname{val}(n-1,n)$. Use $H,U_i$ from the decision recurrence and set $p_i=U_i-U_{i+1}$ for $1\le i\le n$. Put $p_{n+1}=0$. The function $U_1-U_2$ of the trial ratio is continuous at $r\in(0,1)$ by the explicit recurrence. The feasibility criterion at and on the right of $r$ gives $p_1=1$. Also $U_2<(n-1)r$, since in the clipped branch $H(U_2)-U_2=n(1-r)+r>1$. Thus all tangencies are on the root branch, with
$$
 q_i=\left(\frac{U_{i+1}}{(n-1)r}\right)^{1/n},\qquad
 1>q_1>\cdots>q_{n-1}>q_n=0 .
$$
The strict ordering follows from $H(x)>x$. While the rejection remains available on draw $i$, accept the top $t_i=p_{i+1}/p_i$ quantiles. For $i<n$ the reciprocal $1/t_i$ is the secant slope of $H$ over $[U_{i+2},U_{i+1}]$, and $H'(x)=1/q$ at a positive root-branch input with minimizer $q$. Thus $q_{i+1}<t_i<q_i$, also at the first interval of $H$ by continuity and strict concavity. At $i=n$ reject if still required.

## The short body

Give a decreasing survival function the successive levels $q_1,\ldots,q_{n-1}$ on intervals from height zero to height one. To choose their widths, start with $w_1=1$. For $n\ge3$ set $w_2=(1-q_1)/q_2$, and for $3\le i<n$ set $w_i=w_{i-1}/q_i$. Normalize all widths by their sum and denote the results by $h_i$. Set survival to zero above one. This defines a body $Y$ with escaped mean $c=1-\mathbb EY>0$. For $n=2$ there is just one interval of width one.

For $n\ge3$, the consecutive right endpoints are $a_{n-1},a_{n-2},\ldots,a_1=1$ of the rejected-cost recursion $a_{j+1}=\int_0^{a_j}S_Y(z)\,dz$. Indeed the integral up to the second endpoint is $q_1 h_1+q_2 h_2=h_1$, and each later interval contributes $q_i h_i=h_{i-1}$. At the first endpoint the integral is $q_1h_1=a_n$. The latter identity alone is needed when $n=2$. With $n-i+1>1$ draws left the optimal decision while a rejection is owed accepts above $a_{n-i}$, rejects below it, and may mix at equality. This follows from minimizing one rejected value, whose expected cost if left to the last draw is the normalized mean $a_1=1$. Equivalently approximate the compact pair by a rare exceptional draw with mean kept at one and pass to the min recursion. Each $t_i$ falls in the atom at the corresponding endpoint, so the indicated policy is Bellman-optimal on the compact body, collecting $c$ at every live state.

On layer $q_i>0$ the expected rejected mass equals the signed suffix sum $q_iU_i-U_{i+1}$: a term $(q_ip_j-p_{j+1})_+$ is positive exactly when $j\ge i$. By tangency the sum equals $n(1-r)q_i+rq_i^n$. Thus the selected layer mass is exactly $r(nq_i-q_i^n)$ on each positive body gap. The policy is exhausted only on the last draw when the rejection is still owed, an event of probability $p_n=n(1-r)$. Its live mass is therefore $n-p_n=rn$. Adding the escaped contributions proves exact short ratio $r$. The [uniqueness theorem](../../extremal/uniqueness.md) identifies this constructed pair with the limit of every normalized short minimizing sequence.

## The longer ratio

Write $N=n+1$ and $v(t,j)=D_{t,t-j}-(t-j)$ for $j$ rejections still owed, where $D$ uses the same compact pair. Both boundaries are zero: $v(t,0)=0$ and $v(j,j)=0$. For $0<j<t$,
$$
 v(t,j)=v(t-1,j)+
 \mathbb E\bigl(1-Y+v(t-1,j-1)-v(t-1,j)\bigr)^+ .
$$
Subtract $t-j$ in the Bellman recursion and use $\mathbb E(Y-d)^+=\mathbb EY-d+\mathbb E(d-Y)^+$ and $\mathbb EY+c=1$. The diagonal boundary accounts for forced rejections even though $1-Y$ has positive mean.

The online reward at $N$ is $N-2+v(N,2)$. The prophet reward is $N-b$ with
$$
 b=\sum_{i=1}^{n-1}h_i\bigl[2q_i^N+N(1-q_i)q_i^{N-1}\bigr].
$$
This integrates the expected layer count among the two smallest body observations. Their sum is subtracted from the total expected body and escaped reward $N$. The limiting sign is therefore computable without an optimization at the longer horizon.

## Exact finite replay

Run `python3 verify.py` from this directory. For all 63 short horizons $2\le n\le64$ the longer ratio of the short optimizer is strictly smaller. The smallest certified separation in this range is at least $711105/10^9$, at $n=64$. This conclusion concerns every normalized minimizing sequence for each short horizon, by uniqueness and convergence at the longer horizon.

Floating point only proposes a bracket for $r$. Both signs are proved by the integer decision recurrence; all remaining calculations round integers outward. For fixed $x$, $H_r(x)$ decreases with $r$ since the coefficient of $r$ in $n(1-r)+rq^{n-1}+x/q$ is negative. The map increases in $x$. Consequently the upper-$r$ orbit bounds the true inputs and root layers below, and the lower-$r$ orbit bounds them above. The script propagates these enclosures through the widths, atom masses, Bellman updates, and the two-smallest count integral, and compares a long upper bound against a short lower bound at each horizon.

The longer replay `python3 verify.py --maximum 100` also passes. Across all 99 short horizons $2\le n\le100$, the smallest certified separation is at least $452433/10^9$, at $n=100$.
