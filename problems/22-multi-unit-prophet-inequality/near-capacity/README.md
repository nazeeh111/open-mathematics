# The first interior pair at large capacity

For every integer $k\ge 5000$,
$$
\operatorname{val}(k,k+2)<\operatorname{val}(k,k+1).
$$
This follows from an upper bound on one-rejection regret for every iid law, and a lower bound on two-rejection regret for an explicit three-atom iid law. The arithmetic in both bounds is verified with rational numbers by running `python3 verify.py`.

## One rejection

Set $n=k+1$ and scale the law to $\mathbb E X=1$. The prophet and an optimal policy can each accept exactly $n-1$ draws because the rewards are nonnegative. Write $D$ for the excess expected rejected value of the optimal policy over the prophet's expected minimum $b$. The relative regret is $D/(n-b)$.

Let $Y=(1-X)_+$ and apply an optimal one-selection policy for $Y$ to the first $n-1$ draws, treating a selection of $Y=0$ as no selection. When it selects a positive $Y_i$, reject $X_i=1-Y_i$. If there is no positive selection, reject the last draw, which has conditional mean one. The expected rejection cost is $1-V_{n-1,1}(Y)$, where $V$ is the optimal online reward for the indicated number of draws and selections. Also,
$$
\min_i X_i\ge 1-\max_i Y_i.
$$
Let $\beta_m$ be the sharp additive one-selection prophet constant for $m$ iid draws in $[0,1]$. By using a uniformly chosen $(n-1)$-element subset of the $n$ draws, the expected decrease of the maximum is at most $1/n$. Indeed, a chosen maximizing index is omitted with probability $1/n$, and the range is at most one. It follows that
$$
D\le \mathbb E\max_{i\le n}Y_i-V_{n-1,1}(Y)
  \le \beta_{n-1}+1/n.
$$
Since $b\le1$, the relative regret is at most $(\beta_{n-1}+1/n)/(n-1)$.

### A uniform bound on the additive constant

The Hill–Kertz characterization for $m\ge2$ gives $\beta_m$ as the unique positive parameter $\beta$ satisfying
$$
(m-1)(\eta_m-\eta_{m-1})=1,\qquad
\eta_0=\frac{\beta}{m-1},\qquad
\eta_{j+1}=\frac{m}{m-1}\eta_j^{\,1-1/m}+\frac{\beta}{m-1}.
$$
This is their bounded additive problem. [Allaart, Section 2, following Remark 2.5](https://sites.math.unt.edu/~allaart/papers/Poisson-prophet.pdf)

Take the trial parameter $\beta=1/8$. Write $F(x)=x(1-\log x)$ for $x>0$ and $F(0)=0$. For $0\le x\le1$, the recurrence increases $x$ by at least $(\beta+F(x))/(m-1)$, using $e^w\ge1+w$. The function $F$ is nondecreasing on $[0,1]$. Partition $[0,11/20]$ into 100 intervals of width $d=11/2000$. While an iterate is in the interval starting at $x_i=id$, its next increase is at least $(\beta+F(x_i))/(m-1)$. The number of iterates starting in that interval is at most $1+(m-1)d/(\beta+F(x_i))$, since these iterates are increasing and successive starts in the interval differ by at least that increment.

The verifier uses the first forty terms of $-\log x=\sum_{j\ge1}(1-x)^j/j$ to lower bound $F(x)$ at positive grid points, with zero used at the origin. It verifies
$$
\sum_{i=0}^{99}\frac{d}{\beta+F(x_i)}<\frac{979}{1000},
\qquad \beta+F(11/20)>1.
$$
For $m\ge5000$ one has $100+(m-1)(979/1000)\le m-1$, so $\eta_{m-1}\ge11/20$. If $\eta_{m-1}\le1$, the trial parameter gives $(m-1)(\eta_m-\eta_{m-1})\ge\beta+F(11/20)>1$. If $\eta_{m-1}>1$, continuity from $\beta=0$ gives a smaller positive trial parameter at which $\eta_{m-1}=1$, with residual then equal to one plus that parameter. In either case the residual varies continuously from zero at $\beta=0$ to above one for some $\beta\le1/8$, proving $\beta_m<1/8$.

## Two rejections

Set $n=k+2$. Take $X=1-Y$, where $Y=1$ with probability $\lambda_1/n$, $Y=9/20$ with probability $\lambda_2/n$, and $Y=0$ otherwise. Use $\lambda_1=11/10,\lambda_2=7/2,\lambda=\lambda_1+\lambda_2=23/5$. Minimizing the costs of the two rejections is equivalent to maximizing the savings $Y$ from them. An optimal savings policy can use exactly two selections because $Y\ge0$. For instance, when the number of remaining draws equals the number of remaining slots, selecting all remaining draws weakly dominates any other continuation. Thus the expected original reward regret equals
$$
\mathbb E[\text{sum of top two }Y_i]-V_{n,2}(Y).
$$

### Offline savings bound

Put $B_n(z)=\mathbb E[\min(2,\operatorname{Bin}(n,z/n))]$. Summing the two positive layers of $Y$ gives the offline savings $(11/20)B_n(\lambda_1)+(9/20)B_n(\lambda)$. Since
$$
B_n(z)=2-2(1-z/n)^n-z(1-z/n)^{n-1}
 \ge 2-(2+z)e^{-z}-\frac{z^2}{n-z},
$$
the offline savings exceed $701/500-\lambda^2/(n-\lambda)$. Here the inequality follows from $(1-z/n)^n\le e^{-z}$ and $e^{-z}\le1$. The verifier checks that the weighted value from $2-(2+z)e^{-z}$ alone exceeds $701/500$, using the Taylor polynomial through degree 30 as a rational lower bound on $e^z$.

### Online savings bound

Let $h=1/n$, $v=(v_1,v_2)$, $v_0=0$, and write a Bellman update as $T_h(v)=v+hG(v)$, where
$$
G_j(v)=\lambda_1(1-v_j+v_{j-1})_+
          +\lambda_2(9/20-v_j+v_{j-1})_+,\qquad j=1,2.
$$
This form holds for the value vectors used here, which have $0\le v_1\le v_2$. In particular a zero observation gives no improvement. The full Bellman update also makes sense for arbitrary vectors by writing its $j$-th component as the expected maximum of $v_j$ and $Y+v_{j-1}$, with $Y$ drawn at rates $h\lambda_1,h\lambda_2$. It preserves $0\le v_1\le v_2$, is coordinatewise nondecreasing, and is nonexpansive in the sup norm. The latter follows since each maximum changes by at most the largest coordinate change. Also $\|G(v)\|_\infty\le\lambda$ whenever $0\le v_1\le v_2$, and $G$ is $2\lambda$-Lipschitz.

Compare one step of length $h$ with $l$ consecutive steps of length $h/l$, starting at $v$ in this same domain. After $i$ of the refined steps the vector has moved by at most $ih\lambda/l$, so its $G$ differs from $G(v)$ by at most $2i h\lambda^2/l$. Summing the discrepancies in updates gives a local error of at most $\lambda^2 h^2$. By nonexpansiveness, replacing all $n$ steps of length $1/n$ by $nl$ steps of length $1/(nl)$ gives an endpoint error of at most $\lambda^2/n$. Compare $n$ and $m$ through the common refinement $nm$, with $m=10000$. This yields an error of at most $\lambda^2(1/n+1/m)$.

For $m=10000$ the verifier applies the Bellman updates with upward rounding to multiples of $10^{-9}$ and obtains an upper bound below $1251/1000$ on the two-selection value. The rounding is valid by monotonicity of the update. Moreover the two rounded entries stay ordered because the update preserves order and both entries use the same rounding rule. Thus the online savings at horizon $n$ are below $1251/1000+\lambda^2(1/n+1/10000)$.

Combining these bounds gives regret exceeding $7/50$ for every $n\ge5000$. Since $0\le X\le1$, the original prophet's reward is at most $n$, giving relative regret greater than $7/(50n)$.

## Comparison

For $k\ge5000$, the one-rejection argument yields
$$
\operatorname{val}(k,k+1)\ge1-\frac{1/8+1/(k+1)}{k}.
$$
The two-rejection law gives $\operatorname{val}(k,k+2)<1-7/[50(k+2)]$. The required strict ordering follows from $7k/[50(k+2)]>1/8+1/(k+1)$, checked at $k=5000$. The left side increases and the right side decreases with $k$.

## More than one forced rejection

For fixed $r<n$, let $b_{m,r}$ be the supremum of the *additive* top-$r$ prophet advantage over iid laws in $[0,1]$ at horizon $m$, allowing $r>m$. The same argument gives
$$ b_{n,r}\le n[1-\mathrm{val}(n-r,n)]
\le \frac{n}{n-r}(b_{n-r,r}+r^2/n).$$
For the left inequality take $X=1-Y$ and use the fact that the original prophet is at most $n$. The degenerate law $Y=1$ has zero advantage and can be omitted. For the right inequality use the first $n-r$ draws to choose up to $r$ positive savings $(1-X)_+$, rejecting those draws. Reject the remaining required number among the reserved last $r$ draws, each of conditional mean one. A uniformly deleted set of $r$ positions loses at most $r^2/n$ in expected top-$r$ savings since each of the chosen top positions is deleted with probability $r/n$. The original prophet has mean at least $n-r$ under unit-mean normalization. The argument identifies the bounded additive comparison that would extend the two-rejection result to further diagonals.
