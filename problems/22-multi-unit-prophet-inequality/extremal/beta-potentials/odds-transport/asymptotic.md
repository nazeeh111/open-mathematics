# A range of increasing ratios under the odds transform

Fix $0<s<1$, $c=1-s$ and the mean-one compact potential $H(p)=c+\min(p,s)$. Let $k=k_n\ge1$ with $k_n/n\to t<s$ as $n\to\infty$. Use $R_{n,k}(H)$ here for the optimal ratio of this particular law. For the [balanced odds transform](README.md) from $n$ to $N=n+1$ at capacity $k_n$,
$$
 \lim_{n\to\infty} n^2\bigl[R_{N,k}(TH)-R_{n,k}(H)\bigr]
 =\frac{(1-s)^2(s-t)}{(1-t)(1-s+t)^2}>0 .
$$
For fixed capacity the limit is $s$. This establishes an eventual obstruction across a range of capacities for the proposed law transformation. The extremal laws defining $\operatorname{val}$ can still have a decreasing ratio.

**Short rewards.** The body pays one with probability $s$ and zero otherwise. Write $P,D$ for its compact prophet and online rewards, including the bonus $c$ per draw for the prophet and per live draw online. The prophet is $nc+\mathbb E\min(k,\operatorname{Bin}(n,s))$. An optimal policy may fill the capacity and keep the final slot until the last draw: if a simulated policy would use that slot earlier, wait and use it on the last draw instead. The expected extra bonus plus last body draw is at least $c+s=1$, covering the displaced body reward. Thus the online reward is exactly $nc+s+\mathbb E\min(k-1,\operatorname{Bin}(n-1,s))$. The first $k-1$ slots can collect the first available ones. Since $k/n\to t<s$, the binomial lower-tail bound makes both expected deficits from the caps exponentially small (also after multiplying by any fixed power of $n$). In particular $P=nc+k+o(1/n)$ and $P-D=c+o(1/n)$.

**Long rewards.** Write $m=n-k$, and let $Y'$ be the new body. Its mean and positive mass are both $s$, its upper endpoint is $M'=1+c/m$, and its average reward in its top $\gamma$ fraction for fixed $0<\gamma<s$ is
$$
 1+\frac{c}{m}(1-d_\gamma^m),\qquad d_\gamma=\frac{\gamma(1-s)}{s(1-\gamma)}<1 .
$$
These follow by evaluating the hinge formula. In particular $m\mathbb E(Y'-1)^+\to sc$: the upper bound is $sc$ by the endpoint and positive mass, while the lower limit is at least $\gamma c$ for every $\gamma<s$ by the top-$\gamma$ reward.

The one-slot online value at two draws is $2c+s+\mathbb E(Y'-1)^+$ since its one-draw threshold is $c+s=1$. This value exceeds $M'$ for all sufficiently large $m$. Each additional one-slot draw thereafter contributes exactly $c$. An upper bound on the $k$-slot online value $D'$ is the one-slot value plus $(k-1)M'$: a one-slot policy can simulate the entire full policy and collect just its last selection, accumulating exactly the same live bonuses. For the lower bound use at most $k-1$ selections during the first $N-2$ draws on the top $\gamma$ fraction, with $t<\gamma<s$, then use the one-slot optimum during the final two. This keeps a live slot throughout the initial phase. Its loss relative to collecting $(k-1)M'$ in that phase is $o(1/n)$ by the binomial lower tail and the exponential factor $d_\gamma^m$. Consequently
$$
 D'=Nc+s+(k-1)(1+c/m)+sc/m+o(1/m).
$$
The exact prophet update gives $P'=Nc+k+kc/m+o(1/m)$, whence $P'-D'=c+c^2/m+o(1/m)$. Finally $P'/P=1+(1-k/P)/m$ exactly, $P/n\to c+t$ and $P'/n\to c+t$. Substituting these quantities into
$$
 R_{N,k}(TH)-R_{n,k}(H)
 =\frac{(P-D)(P'/P)-(P'-D')}{P'}
$$
yields the claimed limit.

At every finite pair, the [ordinary rare-tail approximation](example.md) converges to both compact rewards before and after transport. Therefore ordinary laws can be chosen separately at each $n$ with both ratio errors below $n^{-3}$, giving the same positive limit. These families test the specified transform rather than the two unrestricted infima.
