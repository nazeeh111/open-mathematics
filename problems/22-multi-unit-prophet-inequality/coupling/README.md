# Horizon couplings and their limits

Write $V_{n,k}(F)$ for the optimal online value and $P_{n,k}(F)$ for the expected top-$k$ sum under the law with CDF $F$.

The [classification theorem](../layer-matching/layers.pdf) now covers all horizons for the first transformation below. For $1\le k\le n<N$, matching the prophet count at every level decreases the online value weakly for every law exactly when $n=k$, or $k=1$ and $n\mid N$. See the [two exact calculations](../layer-matching/). The [comparison of the infima](../monotonicity/) allows a different law at each horizon.

## Matching prophet values at adjacent horizons

For a tail probability $q$, let $B_{n,k}(q)=\mathbb E[\min(k,\operatorname{Bin}(n,q))]$. This polynomial is strictly increasing on $[0,1]$ for $n\ge k$. Replacing every tail probability $q$ by $B_{n+1,k}^{-1}(B_{n,k}(q))$ preserves the expected prophet value by integrating capped counts over reward thresholds.

For $n=2$ and $k=1$, choose a CDF $G$ with values $(1/3,7/8,63/64,1)$ at rewards $(0,10,11,12)$. The short law is $G^3$ and the long law is $G^2$. Both maxima have CDF $G^6$, so these laws implement the matching transform exactly. The optimal online value rises by $179066041/10871635968>0$. This rules out a pointwise comparison of the online values using this transform, even for one slot.

## Integer multiples

For $m\ge 1$, set $H=F^{1/m}$. Divide $mn$ independent draws from $H$ into $n$ consecutive blocks of $m$. Their maxima are independent draws from $F$. Conditional on each observed block maximum in the short problem, draw a simulated block from the corresponding conditional law and run the long policy through that block. This is adapted to the short problem, since only the current block maximum is needed to generate the current simulated block. The joint law of the simulated blocks is exactly the long iid law. If the simulated policy makes at least one selection in the block, take the maximum in the short problem. The number of short selections is at most the number of simulated long selections, so the short policy is feasible.

For $k=1$ this gives $V_{mn,1}(H)\le V_{n,1}(F)$. The overall maximum is the same under the coupling, giving $\mathrm{val}(1,mn)\le\mathrm{val}(1,n)$. The same simulation dominates every long policy that selects at most once from each block for any $k$. For arbitrary long policies let $X_1,\ldots,X_m$ denote a block of independent draws from $H$, and put $M=\max_j X_j$. In a block with at least one selection, replacing the selected rewards by the block maximum loses at most the sum of all the block rewards other than one maximum, namely $\sum_j X_j-M$. Consequently
$$
V_{mn,k}(H)\le V_{n,k}(F)+n\mathbb E\left[\sum_j X_j-M\right].
$$
Also $P_{mn,k}(H)\ge P_{n,k}(F)$, because the full list contains each block maximum. By integrating over $q(t)=\Pr_H(X_1>t)$ the error term equals $n\int_0^\infty [mq(t)-1+(1-q(t))^m]\,dt$, which is at most $n\binom m2\int_0^\infty q(t)^2\,dt$ by the two-term inclusion-exclusion bound.

For sparse laws satisfying $mn\Pr_H(X_1>0)\le\lambda$, the error in the ratio is at most $\lambda(1+\lambda)/(2n)$. Indeed,
$$
P_{mn,k}(H)\ge\int_0^\infty [1-(1-q(t))^{mn}]\,dt
\ge\int_0^\infty \frac{mnq(t)}{1+mnq(t)}\,dt,
$$
where the second bound follows from $(1-q)^{-mn}\ge 1+mnq$, with the endpoint $q=1$ handled by continuity. At each reward threshold the collision bound is at most $\lambda(1+\lambda)/(2n)$ times the last integrand, using $(m-1)q(t)\le\lambda/n$.

A ratio comparison for every law under this transform fails for $m=2$, $n=3$, $k=2$. Use $H$ with CDF values $(1/5,1/3,127/128,1)$ at rewards $(0,10,11,12)$. The exact ratios obey
$$
\frac{V_{3,2}(H^2)}{P_{3,2}(H^2)} < \frac{V_{6,2}(H)}{P_{6,2}(H)}.
$$
The ratios are approximately $0.995751$ and $0.996154$. The counterexample compares two coupled laws and leaves the worst-case ratio ordering open.

## Optimizing independent thinning over every keep probability

Take $k=1$, $n=2$, and a base law with masses $(2/5,1/10,1/2)$ at $(0,5,9)$. Its short online value is $7$ and its prophet value is $36/5$, giving ratio $35/36$. At horizon three, replace each draw independently with zero with probability $1-s$, where $0<s\le1$. If $v_t$ is the thinned online value for $t$ draws, then $v_1=5s$ and $v_2=10s-3s^2$. This uses $v_1\le5$, so with two draws both positive values are accepted at the first draw. With three draws, continuing with the two-draw optimum after any first-draw rejection yields the following two attainable rewards divided by $s$:
$$
A(s)=15-9s+\frac95s^2,\qquad
D(s)=\frac{29}{2}-8s+\frac32s^2.
$$
Here the first draw is accepted if positive for $A$, and only at $9$ for $D$. The prophet value divided by $s$ is $C(s)=15-\frac{42}{5}s+\frac{79}{50}s^2$. The two differences from the short ratio, in common units, are
$$
1800[A(s)-\tfrac{35}{36}C(s)]=750-1500s+475s^2,
\qquad
1800[D(s)-\tfrac{35}{36}C(s)]=-150+300s-65s^2.
$$
The first polynomial decreases on $[0,3/5]$, where its minimum is $21$. The second increases on $[3/5,1]$, where its minimum is $33/5$. Thus the longer law has strictly higher online-to-prophet ratio for every keep probability, even if the keep probability is chosen after seeing the base law.

The same phenomenon holds for $k=2$, $n=3$. Take masses $(11/100,1/20,21/25)$ at $(0,7,8)$. The short ratio by Bellman recursion is $r=2230424/2240359$. Each of the following four-draw policies accepts $8$ when a slot is available and rejects $0$. The pairs indicate whether to accept $7$ with one or two available slots, in order of increasing remaining horizon from one to four.

| Keep probability interval | Acceptance pairs |
| --- | --- |
| $[0,73/100]$ | $(1,1),(1,1),(1,1),(1,1)$ |
| $[73/100,89/100]$ | $(1,1),(1,1),(0,1),(0,1)$ |
| $[89/100,1]$ | $(1,1),(1,1),(0,1),(0,0)$ |

For each fixed policy, its reward and the four-draw prophet value are polynomials in $s$ of degree at most four with zero constant term. Consequently $(\text{policy reward}-r\cdot\text{prophet})/s$ is cubic. Map each interval linearly to $[0,1]$ and write the resulting cubic as $\sum_{i=0}^3 b_i\binom3i u^i(1-u)^{3-i}$. The exact replay obtains the coefficients from the samples at $u=0,1/3,2/3,1$ and verifies all are larger than $47/10000$. This proves positivity throughout each interval because the four basis polynomials are nonnegative and sum to one. The sample at $s=0$ uses the common linear term of the two unnormalized rewards, which comes from exactly one positive draw.

## Endpoint pairs

For every $n>k$, consider the uniform law on $\{0,1,2\}$. Following an initial draw of $1$, rejection loses at least one unit if the remaining draws are all $0$, while acceptance loses at least one unit if the remaining draws are all $2$. Each continuation has conditional probability $3^{-(n-1)}$, and future draws are independent of the first decision. The total expected regret is at least $3^{-n}$, giving $\mathrm{val}(k,n)\le 1-3^{-n}/(2k)<1$. Taking all $k$ draws achieves $\mathrm{val}(k,k)=1$, establishing strict decrease for the adjacent pair $k$ to $k+1$.

Run `python3 replay.py` for the exact finite-law obstructions.
