# Optimal one-selection flows couple by deleting a rejection

At one selection, the unique optimal ordered-cut flows at horizons $n+1$ and $n$ can be coupled by deleting one rejection, for every $n\ge1$. This is a claim about coupling the two optimal decision-time distributions. The strict comparison of their optimized values is also known from the [one-selection proof](../../../single-unit.md).

Let $x_i^{(n)}$ be the probability the selection is still available when $i$ draws remain. Deleting one rejection shifts the selected index by either zero or one. The [selection interlacing condition](../README.md) specializes to
$$
x_i^{(n+1)}\le x_i^{(n)}\le x_{i+1}^{(n+1)}
\qquad(1\le i\le n).
$$
At one selection the word is determined by that single index. The two inequalities are sufficient by taking the two selected indices as inverse distribution functions of the same uniform variable, then deleting before or after the selection according to the realized shift.

## Comparison with one extra remaining draw

For $n=1$ the short word consists of its sole selection, and deleting the unique rejection from a two-draw word yields it. In the recurrence arguments below assume $n\ge2$. Use the [scalar contact recurrence](../../../extremal/single-unit-transfer/README.md), writing $r_n=\operatorname{val}(1,n)$, $a_n=1/r_n-1$, and $t_i=t_i^{(n)}$. It gives $t_0=0,t_n=1$ and
$$
x_i^{(n)}=nr_n(t_i^{n-1}-t_{i-1}^{n-1}).
$$
These contact formulas and their uniqueness apply to any optimal ordered-cut flow, since every cut is tight at the appropriate body-gap layer. Write
$$
F_n(t)=\left(\frac{(n-1)t^n-a_n}{n}\right)^{1/(n-1)}
$$
for the reverse recurrence, on its domain. For $N=n+1$, the sign of $F_N(t)-F_n(t)$ is the sign of
$$
J(t)-a_N,\qquad J(t)=nt^{n+1}-(n+1)F_n(t)^n .
$$
The derivative $J'(t)=n(n+1)t^{n-1}(t-F_n(t))$ is positive. Starting from the common endpoint $1$ and iterating backward, suppose the shifted longer orbit first goes below the shorter one. At the preceding shorter input, the longer map must be strictly smaller, by monotonicity. Because $J$ decreases along the descending shorter orbit, the longer orbit would then stay strictly below at every later iteration. The domain comparisons are valid because the shorter input is now larger than the longer input, which is in the domain of $F_N$. This would end with $t_1^{(N)}<t_0^{(n)}=0$. Hence $t_{i+1}^{(N)}\ge t_i^{(n)}$ throughout.

Subtracting successive contact equations gives
$$
\frac{x_i^{(n)}}{x_{i+1}^{(n)}}
 =\frac{\int_{t_i}^{t_{i+1}}v^{n-1}\,dv}
        {\int_{t_i}^{t_{i+1}}v^{n-2}\,dv}.
$$
The weighted mean on the right increases with both interval endpoints and with the power in the weight. For the exponent comparison, the difference is a nonnegative covariance between $v$ and an increasing power of $v$. Thus each shifted longer ratio is at least the shorter ratio. Multiplying up to the common final survivor probability one proves $x_i^{(n)}\le x_{i+1}^{(N)}$. Summing also gives $Nr_N>nr_n$, because $x_1^{(N)}>0$ and the total visitation mass at each horizon is its length times its value.

## Reduction to the last-draw survivor probability

Put $A_i^{(n)}=\sum_{j\le i}x_j^{(n)}$ and
$$
d_n(A)=1-r_n+A-(n-1)r_n\left(\frac{A}{nr_n}\right)^{n/(n-1)}.
$$
The contact recurrence gives $x_i^{(n)}=d_n(A_i^{(n)})$ and $A_{i-1}^{(n)}=A_i^{(n)}-d_n(A_i^{(n)})$. The function $d_n$ increases to one at $nr_n$. The derivative of $d_N-d_n$ is
$$
\left(\frac A{nr_n}\right)^{1/(n-1)}
 -\left(\frac A{Nr_N}\right)^{1/n},
$$
which can only change sign from negative to positive. Also $d_N(nr_n)<d_n(nr_n)=1$. If $x_1^{(N)}\le x_1^{(n)}$, then $d_N(x_1^{(n)})\le d_n(x_1^{(n)})$ because $A-d_N(A)$ increases and vanishes at $x_1^{(N)}$. Thus $d_N\le d_n$ on $[x_1^{(n)},nr_n]$. Induction in the inverse recurrence gives $A_i^{(N)}\le A_i^{(n)}$. Monotonicity of $d_N$ then yields $x_i^{(N)}\le x_i^{(n)}$.

## Last-draw comparison for $n\ge128$

Evaluate the compact optimizer for the long horizon $N$ at the short horizon $n$. Use its contact parameters $t_i=t_i^{(N)}$, Bellman increments $g_i$, and escaped mean $c=g_N$. The [same-law increment formulas](../../../extremal/README.md#the-same-law-adjacent-increment) give a decrease of $c$ in the online reward. The decrease in the prophet reward is
$$
c+\sum_{i<N}g_i(1-t_i)t_i^{N-1}
 =\sum_{i=1}^{N}g_i(t_i^{N-1}-t_{i-1}^{N-1}).
$$
The equality follows from $g_{i+1}=t_i g_i$. Writing $P_n$ for the short prophet on this law, evaluation of its ratio and the contact formula give
$$
r_n-r_N\le
\frac{N^{-1}\sum_{i=1}^N g_ix_i^{(N)}-c}{P_n}.
$$
For one selection, omitting a uniformly chosen position preserves the maximum with probability at least $n/N$, including under the compact limit. The long online reward is at least $Nc$ by waiting until the last draw. Thus $P_n\ge (n/N)P_N\ge nc/r_N$.

The existing scalar replay and horizon monotonicity give $a_N>1/3$ for $N\ge100$. The contact recurrence yields $t_i^N\ge i/[3(N-1)]$ for $i<N$. Consequently $t_1\ge9/10$ and $-\log c\le\log 3+1<21/10$, by $c=\prod_{i<N}t_i$ and the integral lower bound for $\log((N-1)!)$.

On each interval $[t_i,t_{i+1}]$ for $1\le i<N$, denote the weighted mean above by $M_i$. Its weight ratio is at most $9/4$. Indeed, with $z_i=t_i^{N-1}$,
$$
(t_{i+1}/t_i)^{N-2}\le z_{i+1}/z_i
 =1+\frac{x_{i+1}^{(N)}}{\sum_{j\le i}x_j^{(N)}}
 \le1+\frac1{t_i}\le\frac{19}{9}<\frac94.
$$
After rescaling to $[0,1]$ and dividing the weight by its minimum, the integral of $u-3/5$ is at most
$(9/4)(2/5)^2/2-(3/5)^2/2=0$ under that weight. Thus $M_i\le t_i+(3/5)(t_{i+1}-t_i)$, and
$$
\log(M_i/t_i)\le \tfrac23\log(t_{i+1}/t_i)
$$
using $t_{i+1}/t_i\le10/9$. Multiplying the bounds for $g_i x_i^{(N)}/(g_{i+1}x_{i+1}^{(N)})=M_i/t_i$ gives $g_i x_i^{(N)}/c\le t_i^{-2/3}$. Therefore
$$
\sum_i(g_i x_i^{(N)}/c-1)
 \le \frac23\frac{10}{9}(-\log c)\le\frac{14}{9},
\qquad
r_n-r_N\le\frac7{6nN},
$$
where $r_N\le3/4$.

Finally, $x_1^{(n)}=nr_n(a_n/(n-1))^{(n-1)/n}$. For this formula at fixed $r$, the derivative of its logarithm with respect to real $n$ is $-\log((n-1)/a)/n^2$. At fixed $n$ the absolute derivative with respect to $r$ is at most four for $1/2\le r\le3/4$. The lower endpoint is the [one-selection half guarantee](../../../extremal/positive-frequency.md). Since $a\le1$ in this range, integrating the two changes gives
$$
\log x_1^{(N)}-\log x_1^{(n)}
\le-\frac{\log(n-1)}{N^2}+\frac{14}{3nN}<0
\qquad(n\ge128).
$$
For the strict sign, $\log127>24/5$ and $(14/3)(129/128)<24/5$.

Run `python3 verify.py` to check both interlacing inequalities for $1\le n<128$ and the constants used above. The replay brackets the scalar recurrence by integer root bounds. Floating-point values only nominate intervals, and integer comparisons check their validity.
