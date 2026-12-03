# A single-unit compact optimizer improves at the next horizon

For $k=1$ and every $n\ge2$, **every** compact optimizer for horizon $n$ has a strictly smaller ratio at horizon $n+1$ when its body law and escaped mean are held fixed. The compact pair is the limit of a single sequence of ordinary laws at both horizons. This strengthens the optimized horizon comparison in the [single-unit proof](../../single-unit.md).

## Reduction from stationarity

Write $r=\mathrm{val}(1,n)$ and $a=1/r-1>0$. Let $(Y,c)$ be any [compact optimizer](../../compact.md), with Bellman values $D_0=0$ and $D_i=D_{i-1}+c+C_Y(D_{i-1})$, where $C_Y(d)=\mathbb E(Y-d)^+$. By [extremal stationarity](../README.md), $c>0$ and $Y$ has both a zero atom and a positive atom. In a one-selection word, let $x_i$ be the visiting probability when $i$ draws remain. At a small positive height below $D_1$ and all positive body atoms, only the final live threshold $D_0=0$ is below the height. The tangent slope gives $x_1=rn(1-q)^{n-1}>0$, where $q=\Pr(Y>0)\in(0,1)$. Since $x_1\le\cdots\le x_n=1$, every live threshold is occupied. All positive live thresholds are distinct since $c>0$. The positive body atoms therefore equal $D_1,\ldots,D_{n-1}$ by the threshold-to-atom correspondence.

Let $g_i=D_i-D_{i-1}$ and normalize $g_1=1$ by scale invariance. Then $g_n=c$. On the gap $(D_{i-1},D_i)$ for $1\le i<n$, let $q_i$ be the survival probability and set $t_i=1-q_i$. The Bellman equations give $g_i-g_{i+1}=g_i q_i$, so $g_{i+1}=g_i t_i$. Put $t_0=0$ and $t_n=1$. The $t_i$ are strictly increasing because the body has positive mass at zero and every listed atom.

The tangent slope on gap $i$ is $\sum_{j\le i}x_j=rn t_i^{n-1}$. Its tangent intercept is $1-x_i$, the probability of having already selected before reaching the state with $i$ draws left. Since $B_n(q)=1-(1-q)^n$, the intercept identity reads
$$
1-x_i=r\bigl[1-n t_i^{n-1}+(n-1)t_i^n\bigr].
$$
Subtracting the neighboring cumulative slope yields $x_i=rn(t_i^{n-1}-t_{i-1}^{n-1})$. At $i=n$ the same formula follows from $\sum_{j\le n}x_j=rn$ and $t_n=1$. Substitution, using $x_n=1$ for the last recurrence equation, gives
$$
(n-1)t_i^n=a+n t_{i-1}^{n-1},\qquad 1\le i\le n.
$$
Each iterate is strictly increasing in $a>0$, so $t_n=1$ characterizes at most one positive parameter. Existence follows from compact stationarity.

At horizon $n+1$ the online increment is $c$, because the new threshold $D_n$ exceeds the largest body atom $D_{n-1}$. The prophet increment is $c+\sum_{i<n}g_i(1-t_i)t_i^n$ by the [same-law increment formula](../README.md#the-same-law-adjacent-increment). Thus the desired strict improvement is equivalent to
$$
\sum_{i<n}g_i(1-t_i)t_i^n>a g_n. \tag{1}
$$

## An inequality for all horizons at least 100

Put $M=n-1$ and
$$
w_i=g_i(t_i^n-t_{i-1}^n)\quad(1\le i\le n),\qquad
w_{n+1}=g_n\frac{n}{M}(1-t_{n-1}^{n-1}).
$$
By the terminal recurrence, $M w_{n+1}=(1+a)g_n$. Summation by parts gives $\sum_{i=1}^n w_i=g_n+\sum_{i<n}g_i(1-t_i)t_i^n$. Hence (1) is equivalent to $\sum_{i=1}^n w_i>M w_{n+1}$.

For $1\le i\le n$, put $\beta_i=w_i/w_{i+1}$ and $u_i=t_{i-1}/t_i$. Taking recurrence differences gives
$$
\beta_i=\frac{n-1}{n}\frac{1-u_i^n}{1-u_i^{n-1}}
=\frac{\int_{u_i}^{1} v^{n-1}\,dv}{\int_{u_i}^{1} v^{n-2}\,dv}.
$$
This also holds at $i=n$ by the definition of $w_{n+1}$. The last quotient is a mean of $v$ under a nondecreasing weight, so $\beta_i\ge(1+u_i)/2$ and $\beta_i\le1$. For the lower bound, subtract the midpoint $m_i=(1+u_i)/2$ from $v$ and subtract $m_i^{n-2}$ from the weight. The product is pointwise nonnegative and the removed constant weight has integral zero against $v-m_i$.

For products of factors in $[0,1]$, $\prod_{j=i}^n\beta_j\ge1-\sum_{j=i}^n(1-\beta_j)$ by induction. Therefore
$$
\sum_{i=1}^n w_i/w_{n+1}\ge n-\sum_{i=1}^n i(1-\beta_i).
$$
Here $\beta_1=(n-1)/n$. For $i\ge2$ use $1-u_i\le-\log u_i$. The weighted log sum telescopes, giving
$$
\sum_{i=1}^n i(1-\beta_i)
 \le \frac1n+\frac12\sum_{i=2}^n i\log(t_i/t_{i-1})
 =\frac1n-\frac12\log(c t_1).
$$
It suffices to show $\log(c t_1)>-2+2/n$.

The exact replay below gives $a_{100}>1/3$. By the [independent single-unit horizon monotonicity theorem](../../single-unit.md), $a_n=1/\mathrm{val}(1,n)-1\ge a_{100}$ for $n\ge100$. Since $t_{i-1}^{n-1}\ge t_{i-1}^n$, iterating the recurrence and expanding its geometric lower bound gives, for $1\le i\le M$,
$$
t_i^n\ge a\bigl[(1+1/M)^i-1\bigr]
 \ge \frac{ai}{M}\left(1+\frac{i-1}{2M}\right).
$$
Using $c=\prod_{i=1}^M t_i$, $\log(M!)\ge M\log M-M+1$, and $\log(1+x)\ge 4x/5$ on $[0,1/2]$ yields
$$
\begin{aligned}
n\log(c t_1)
 &\ge n\log a+\log(M!)-n\log M+(M-1)/5\\
 &\ge n\log a-\log M-4M/5+4/5.
\end{aligned}
$$
The factorial bound integrates $\log x$ on $[1,M]$. The logarithm inequality follows from $\log(1+x)\ge 2x/(2+x)$, by differentiating the difference. Since $\log 3<11/10$, the last display implies $\log(c t_1)>-19/10-(\log M)/n$. For $n\ge100$, $\log(n-1)\le\log 99+(n-100)/99$ and $\log99<5$. Thus $\log M+2<n/10$, giving the required $\log(c t_1)>-2+2/n$. The two numerical logarithm bounds follow from the positive Taylor series for the exponential at $11/10$ and $5$, using terms through degrees five and six respectively. This proves (1) for all $n\ge100$.

## Exact check for the finite range

Run `python3 verify.py` in this directory. Floating-point bisection only nominates rational brackets for $a$. The verifier proves each bracket by checking that its two endpoints give terminal $t_n$ strictly below and above $1$ respectively. For integer numerators $A,L,U$ with scale $S=10^{18}$, an update uses the integer $n$th roots surrounding
$$
\frac{A S^{n-1}+n S L^{n-1}}{n-1},
\qquad
\frac{A S^{n-1}+n S U^{n-1}}{n-1}.
$$
Rounding the lower root down and upper root up encloses the next iterate. Root computation uses integer comparisons. The resulting rational orbit enclosures give a strict lower bound on the left side of (1) above an upper bound on its right side for each $2\le n<100$. At $n=100$ the replay checks that even a rational rounding upward of $1/3$ gives terminal $t_n<1$, proving $a_{100}>1/3$.
