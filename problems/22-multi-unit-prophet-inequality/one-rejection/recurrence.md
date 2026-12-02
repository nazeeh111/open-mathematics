# Scalar decision recurrence for one rejection

For $n\ge2$ and $0<r<1$, set $a=n(1-r)$ and define
$$H(x)=a+\inf_{0<q\le1}(r q^{n-1}+x/q),\qquad x\ge0.$$
For $0\le x\le(n-1)r$ this is $a+nr(x/[(n-1)r])^{(n-1)/n}$. Above that point it is $a+r+x$. In particular $H$ is increasing, concave, and $H(x)-x$ is positive and nondecreasing. Starting from $U_{n+1}=0$, iterate $U_i=H(U_{i+1})$ for $i=n,\ldots,1$. Then
$$\mathrm{val}(n-1,n)\ge r\quad\Longleftrightarrow\quad U_1-U_2\ge1.$$

**Necessity.** Use the [exact quantile game](../characterization.md). A policy can fill capacity whenever remaining capacity equals the remaining horizon, thereby increasing coverage of every quantile layer. Thus the program can restrict to policies with exactly one rejection. Write $p_i$ for the probability that it is still available before draw $i$, $p_1=1$, $p_{n+1}=0$, and $S_i=\sum_{j=i}^n p_j$. On the layer of the highest $q$ quantiles, the mass rejected at step $j$ is at least $(q p_j-p_{j+1})_+$: at most $p_{j+1}$ of this mass can pass through the decision without being rejected. After the rejection, all draws are accepted. The prophet covers $nq-q^n$. A policy attaining ratio $r$ in the quantile game must therefore satisfy
$$\sum_{j=1}^n(qp_j-p_{j+1})_+\le a q+r q^n.$$
The sum on the left dominates every signed suffix sum $qS_i-S_{i+1}$. Rearranging yields $S_i\le H(S_{i+1})$, hence $S_i\le U_i$ by induction. Since $H(x)-x$ is nondecreasing,
$$1=S_1-S_2\le H(S_2)-S_2\le U_1-U_2.$$

**Sufficiency.** Put $b_i=U_i-U_{i+1}>0$ and $b_{n+1}=0$. For $i<n$, $b_i/b_{i+1}$ is the secant slope of $H$ on $[U_{i+2},U_{i+1}]$. Those slopes are at least one and increase as $i$ increases, by concavity. The ratios $t_i=b_{i+1}/b_i$, including $t_n=0$, thus form a nonincreasing sequence in $[0,1]$. While the rejection is available, accept exactly when the draw's upper quantile is at most $t_i$. This gives survival probabilities $b_i/b_1$. For each $q$, the positive terms in $q b_j-b_{j+1}$ form a suffix, whose sum is $q U_i-U_{i+1}$ for some $i$ (or zero). Every such sum is at most $a q+r q^n$ by the defining inequalities for $H$. The actual rejected mass in the layer is this positive-part sum divided by $b_1$. When $b_1\ge1$ it obeys the required bound. Sampling within ties implements the policy for every admissible law. This proves the criterion, including tangencies on the boundary of the quantile interval.

The [integer interval evaluator](decision.py) propagates upper and lower approximations to $U_2$. It then bounds $H(U_2)-U_2$ using monotonicity, including at the switch to the linear branch. Increase the precision if the final interval straddles one. The commands below independently reproduce the ten-decimal bracket derived by the [survival-function proof](README.md).

~~~sh
python3 decision.py 3 0.9336531698
python3 decision.py 3 0.9336531699
~~~
