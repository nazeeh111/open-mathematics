# Positive survival to the forced column

Fix capacity $k\ge1$, let $N>k$ and $R=N-k$, and put $r=\operatorname{val}(k,N)$. For an optimal full quantile flow, let $J$ be the terminal selection run, equivalently the capacity left immediately after the final rejection. There is a constant $\eta_k>0$ such that
$$\Pr(J=k)\ge\eta_k$$
for all sufficiently large $N$, uniformly over optimal full flows. In particular, if $k\ge2$, the expected terminal run exceeds the probability of a nonempty terminal run by a fixed positive amount:
$$\mathbb E J-\Pr(J>0)=\mathbb E(J-1)^+\ge(k-1)\eta_k.$$

## A positive-probability high tier

Normalize the optimizing compact pair $(Y,c)$ to total mean one. The [finite-to-limit estimate](finite-limit-error.md) gives a lower bound on $c$ depending only on $k$. The [positive-frequency result](positive-frequency.md) gives $r$ bounded away from one and the positive-body probability $p\sim\log N/N$. Taking all $k$ selections at the end gets escaped reward $Nc$, so the body prophet reward $P_{N,k}(Y)$ obeys
$$P_{N,k}(Y)=D_{N,k}/r-Nc\ge Nc(1/r-1).$$
The body is supported on $[0,N]$ by the [threshold support theorem](support-size.md). For any $\delta>0$, its top-$k$ reward is bounded above by $k\delta N$ plus the sum of all marks strictly above $\delta N$. Thus $P_{N,k}(Y)\le k\delta N+N^2\Pr(Y>\delta N)$. Choose $\delta>0$ sufficiently small, depending only on $k$. The upper and lower bounds give a constant $\lambda>0$ such that $\Pr(Y>\delta N)\ge\lambda/N$ for all sufficiently large $N$.

## The threshold bounds the cutoff

Consider a live interior state with $j$ slots and $b\ge1$ rejections remaining. Its threshold is $y=D_{b+j-1,j}-D_{b+j-1,j-1}$. An extra slot can augment a virtual $(j-1)$-slot policy by accepting the first strictly high mark the virtual policy rejects. This is feasible and preserves all virtual rewards. If there are at least $j$ high marks, such a rejected mark occurs. For an ordinary law the difference of optimal rewards is therefore at least $\delta N$ times the probability of at least $j$ marks above $\delta N$. For the compact model use ordinary rare-draw approximations and lower-bound the high count by that from the body component, whose hit probability tends to $\Pr(Y>\delta N)$. The finite Bellman values converge, so the same lower bound passes to the compact pair. Equivalently, a virtual compact policy's escaped reward accrues while its slots are live, and the augmented policy remains live at least that long.

Using the term for exactly $j$ hits with hit probability $\lambda/N$,
$$
y\ge \delta N\Pr(\operatorname{Bin}(b+j-1,\lambda/N)\ge j)
  \ge c_k N(b/N)^k
$$
for some $c_k>0$. Indeed $\binom{b+j-1}{j}\ge b^j/j!$, the factor $(1-\lambda/N)^{b-1}$ is bounded away from zero, and $(b/N)^j\ge(b/N)^k$.

The total mass of the forced column is $F=\mathbb E J=rN\Pr(\operatorname{Bin}(N-1,p)<k)$ by [stationarity](README.md#the-order-statistic-measures-at-a-compact-optimum). It converges to $k(1-v_*)>0$, using the zero-atom identity and $p\to0$. In particular $\Pr(J>0)\ge F/k$ is bounded below. On every such word the state remains live at every arrival, since a slot remains immediately after the final rejection and final forced selections fill the remaining positions. At any state with $u$ draws left the threshold is at most $u-1$ since the mean is one. Consequently the last $\lfloor y\rfloor$ arrivals alone contribute at least $(F/k)\lfloor y\rfloor$ to the expected visiting mass at thresholds strictly below $y$.

Let $q=\Pr(Y\ge y)$ be the upper quantile endpoint of the bin of this positive threshold. The threshold occupancy identity gives
$$rN\Pr(\operatorname{Bin}(N-1,q)<k)
=\sum_{d_s<y}x_s\ge (F/k)\lfloor y\rfloor.$$
Here the identity follows by comparing at a height immediately below the atom $y$, where the survival equals $q$. The cutoff $t$ of the state satisfies $t\le q$ by the [binwise characterization](beta-certificate.md). More directly this also follows from Bellman optimality at its threshold. In addition $t\le p$, so $\Pr(\operatorname{Bin}(N-1,t)<k)\ge F/(rN)$. Combining the two bounds shows
$$\Pr(\operatorname{Bin}(N-1,t)<k)\ge c'_k(1+y)/N.$$
For a binomial count $L$ the transform $\mathbb E e^{-L}$ gives
$$\Pr(L<k)\le e^{k-1}\mathbb E e^{-L}
 \le e^{k-1-(1-e^{-1})(N-1)t}.$$
Substituting the lower bound on $y$ from above and taking logs yields
$$ t\le \frac{C_k}{N}\bigl(1+\log(N/b)\bigr)$$
with a constant $C_k$ depending only on $k$.

## The all-rejection path

Starting with all $k$ slots and rejecting every draw until forced, the successive remaining rejection counts are $R,R-1,\ldots,1$. The preceding cutoff estimate sums to a bounded constant along this path. Indeed $\sum_{b=1}^N\log(N/b)\le N$, by comparing the decreasing function $\log(N/x)$ with its integral over $(0,N]$. Also every cutoff is at most $p=o(1)$. For large $N$, $\log(1-t)\ge-2t$ along this path, so the product of rejection probabilities is uniformly bounded below. This path has $J=k$, proving the claim.

For uniform deletion, let $G$ be the run of selections immediately before the final rejection. In the column with one rejection remaining, write $g=\sum_s x_s t_s=\mathbb E G$ and $h=\sum_s x_s(1-t_s)=\Pr(J>0)$. The individual bound $t_s\le p$ gives $g\le p h/(1-p)$. For $k\ge2$, the survival lemma therefore yields
$$\mathbb E G\le \frac{p}{1-p}\bigl(F-(k-1)\eta_k\bigr).$$
By contrast, transfer from an optimal longer flow to an optimal shorter flow by uniform deletion would require $\mathbb E G=R(F_n-F_N)\sim k(1-v_*)p$, where $F_t$ is the forced selection mass in an optimal flow at horizon $t$. The equality holds because deleting the final rejection adds $G$ to the terminal run and all other deletions leave it unchanged. Thus the terminal-run asymptotic rules out exact-to-exact uniform deletion for every fixed $k\ge2$ at large horizons. That statement concerns optimality at both horizons. It leaves open whether uniform deletion can preserve only the longer target ratio.
