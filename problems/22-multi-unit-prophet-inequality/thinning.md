# A one-sided adjacent bound for every capacity

Let $v_n=\mathrm{val}(k,n)$ and $N=n+1$, with $n\ge k\ge1$. Set $d=1/N$. Then

$$
 (1-\delta)v_N\le v_n,\qquad
 \delta=\frac{(k+1)d-1+(1-d)^{k+1}}{k}
 \le \frac{k+1}{2N^2}.
$$

In particular, any upward step has size at most $\delta$, since $v_N\le1$. The estimate holds before taking any limit.

**Online comparison.** Start with any admissible law $F$. At each of $N$ times independently retain a draw from $F$ with probability $1-d$ and otherwise offer zero. This produces another known iid law of positive finite mean. Let $V_{t,j}$ be the online optimum for $t$ unthinned draws with $j$ slots. For $j\ge1$ define $b_{t,j}=V_{t,j}-V_{t,j-1}$, $b_{t,0}=+\infty$ and $C(x)=\mathbb E(X-x)^+$, $C(+\infty)=0$. Dynamic programming gives
$$V_{t+1,j}=V_{t,j}+C(b_{t,j}),\qquad
 b_{t+1,j}=b_{t,j}+C(b_{t,j})-C(b_{t,j-1}).$$
Initially all finite marginals vanish. If the marginals decrease weakly in $j$, then $b_{t+1,j}\ge b_{t,j}$. Also $b_{t+1,j+1}\le b_{t,j}$ because $x+C(x)$ is nondecreasing. This proves the marginal order inductively and implies that $C(b_{t,j})$ decreases weakly in $t$. Hence $t\mapsto V_{t,k}$ has a concave piecewise-linear interpolation, including at zero.

Revealing the full retention mask to the online decision maker in advance can only improve its optimum. Conditional on the mask it faces exactly $L$ iid draws from $F$, where $L$ is the number retained. Its conditional optimum is $V_{L,k}$. Since $\mathbb E L=n$, the actual thinned online optimum is at most $\mathbb E V_{L,k}\le V_{n,k}$.

**Prophet comparison.** Couple the unthinned $n$-horizon prophet by deleting exactly one uniformly chosen position among the $N$ original draws. At any positive reward level condition on $h$ values reaching the level. When $h\le k$, either deletion mechanism leaves $h(1-d)$ hits in expectation and the cap is inactive. When $h\ge k+1$, single deletion leaves the full capped count $k$. Independent deletion leaves at least as many survivors as among the first $k+1$ hits. If $D\sim\mathrm{Bin}(k+1,d)$ of these are deleted, the capped-count shortfall among these hits is $(D-1)^+$. Its mean is
$$\mathbb E D-\Pr(D\ge1)=(k+1)d-1+(1-d)^{k+1}=k\delta.$$
It is also at most $\mathbb E\binom D2=\binom{k+1}{2}d^2$, by counting pairs of deleted hits. Thus the expected thinned capped count is at least $1-\delta$ times its single-deletion counterpart for every $h$. Integrating in the reward level gives the same bound for expected top-$k$ sums. The denominators are positive. Dividing the two comparisons and taking the infimum over $F$ proves the claim.

**Consequence for distant horizons.** For $m>n$ the positive increments telescope to the upper bound
$$v_m-v_n\le \frac{k+1}{2}\sum_{i=n+1}^m i^{-2}
\le \frac{k+1}{2}(1/n-1/m).$$
In particular $v_n+(k+1)/(2n)$ is nonincreasing and bounded below, so $v_n$ converges for each fixed $k$. Existence of the limit was previously claimed in the [Evidence Press release](https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/). This argument supplies a finite one-sided error bound. Bounding the online and prophet effects separately leaves the positive term $\delta$ in the adjacent comparison.

For example, at $k=1,n=2$ take probabilities $(1/2,1/10,2/5)$ on $(0,3,7)$. The exact optimal ratio is $466/481$. At horizon three the thinned law at retention $2/3$ gives $14825/15301$, larger by $43/566137$. The ordinary scalar Bellman recursion and the maximum CDF give these fractions. This illustrates the obstacle for this particular map on laws.
