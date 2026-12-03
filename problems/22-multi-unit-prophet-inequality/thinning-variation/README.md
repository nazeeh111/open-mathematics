# How much can the tight ratio change in one step?

Write $v_n=\operatorname{val}(k,n)$ and $N=n+1$. For each fixed $k$,
$$
 |v_{n+1}-v_n|=O_k(n^{-2}).
$$
The upper bound on decreases uses random blocks of length one or two. A separate estimate on increases is uniform in both parameters. It gives the global bound
$$
 \sum_{n=k}^{\infty}(v_{n+1}-v_n)^+
 \le \frac{1+o(1)}{\sqrt{2\pi k}}\qquad(k\to\infty).
$$
The total variation over all horizons is $\Theta(k^{-1/2})$. These estimates concern the actual infima over laws. An individual positive step smaller than its upper bound would still violate the conjecture.

## Merging random pairs gives the reverse bound

Fix any ordinary long law of mean $\mu$ and write $D_t,P_t$ for its rewards. Independently form $n$ consecutive blocks of IID samples. Each block has one draw and, independently with probability $1/n$, a second draw. Offer the maximum from each block as a short observation. These $n$ maxima are IID. The total original count is $K=n+J$, $J\sim\operatorname{Bin}(n,1/n)$, with $\mathbb EK=N$ and $\operatorname{Var}K=1-1/n$.

Denote the two rewards of the short law by $D',P'$. To simulate its optimal threshold policy, take the first qualifying original observation in each block. The simulated policy takes exactly the same blocks as the short policy. It can ignore the realized current block length when testing the first observation. Only when that observation qualifies and a second exists can it lose reward relative to the block maximum. Conditional on the past and the first observation, the expected loss is at most $\mu/n$ times the indicator of a first-observation acceptance. There are at most $k$ such acceptances on each path. Conditional on all block lengths the original policy is feasible for the announced count $K$. The online reward is concave in the horizon by [Bellman interlacing](../thinning.md), so
$$
 D'\le\mathbb E D_K+k\mu/n\le D_N+k\mu/n. \tag{1}
$$

For the prophet, write $B_t(q)=\mathbb E\min(k,\operatorname{Bin}(t,q))$. The discrete curvature at $t$ is
$$
 2 B_t-B_{t-1}-B_{t+1}
 =q^2\Pr(\operatorname{Bin}(t-1,q)=k-1)
 =\frac{k(k+1)}{t(t+1)}\Pr(\operatorname{Bin}(t+1,q)=k+1).
$$
The formula follows by subtracting adjacent increments $B_{t+1}-B_t=q\Pr(\operatorname{Bin}(t,q)<k)$. Since $B_{t+1}\ge k\Pr(\operatorname{Bin}(t+1,q)=k+1)$ and $B_{t+1}/(t+1)\le B_N/N$ for $t\ge n$, the curvature is at most $(k+1)B_N/(nN)$. Integration over reward height gives the same estimate with $P$ in place of $B$. If $C$ bounds these second differences, the affine line through $(N,P_N)$ with slope $(P_{N+1}-P_{N-1})/2$ exceeds $P_{N+h}$ by at most $Ch^2/2$ on the integer count range. Indeed the successive slope errors in either direction are at most $C/2,3C/2,5C/2,\ldots$. Consequently $\mathbb EP_K\ge P_N[1-(1-1/n)(k+1)/(2nN)]$.

Conditional on $J$ and the sorted rewards, the ranks occupy a uniform permutation (break ties independently). Rank $i\le k$ can be lost only by sharing one of the $J$ pairs with a better rank, with probability at most $2(i-1)J/[K(K-1)]$ for $J>0$. The average of $i-1$ weighted by the top $k$ rewards is at most $(k-1)/2$, since the rewards decrease with $i$. The expected collision loss given $J>0$ and its value is thus at most $P_K(k-1)J/[K(K-1)]$. Here $K\ge N$, so $P_K/K\le P_N/N$ and $K-1\ge n$. Using $\mathbb EJ=1$, the total collision loss is at most $P_N(k-1)/(nN)$. With
$$
 h_{k,n}=\frac{k-1+(k+1)(1-1/n)/2}{nN}
$$
we have $P'\ge(1-h_{k,n})P_N$. Combining with (1) yields
$$
 (1-h_{k,n})v_n\le D_N/P_N+k\mu/(nP_N). \tag{2}
$$

Apply (2) to ordinary mean-one approximants of the normalized long compact optimizer. Its escaped mean $c_N$ contributes $Nc_N$ to the limiting prophet. Thus $v_n-v_N\le h_{k,n}+k/(nNc_N)$. For every fixed $k$, $c_N$ has a [positive lower bound for all sufficiently large horizons](../extremal/finite-limit-error.md). This proves the claimed order on downward steps. The dependence of this bound on $k$ can be large.

## Sharp loss for the thinning benchmark

For $q>0$ define
$$
 e_{k,n}=\max_{0<q\le1}\frac{B_n(q)-B_N(nq/N)}{B_n(q)}.
$$
Extend the quotient continuously by zero at $q=0$. Independent thinning gives $(1-e_{k,n})v_N\le v_n$: starting from any short law, reveal the retention mask to bound the thinned online reward by $D_n$, and integrate the defining benchmark inequality over reward heights. [Thinning argument](../thinning.md)

This is exactly the smallest relative prophet loss bound for that transformation over all short laws, since a Bernoulli law realizes a single positive layer. Sharpness here concerns the benchmark comparison. In particular the Bernoulli law itself has online-to-prophet ratio one.

To evaluate the loss, replace the $n$ equal Bernoulli probabilities $q$ and one zero by $n$ probabilities $p=q(1-t/N)$ and a final probability $ntq/N$, for $0\le t\le1$. The partial derivative of the expected capped sum with respect to one success probability is the chance that the other trials have fewer than $k$ successes. Subtract the derivatives for the final and an ordinary trial. They differ by minus the difference in the two success probabilities times the probability of exactly $k-1$ other successes. Integration gives
$$
 B_n(q)-B_N(nq/N)=\frac nN q^2\int_0^1(1-t)
 \Pr(\operatorname{Bin}(n-1,q(1-t/N))=k-1)\,dt. \tag{3}
$$

Let $d(t,i)=\Pr(\operatorname{Bin}(t,i/t)=i)$ and $c=1-\sqrt{1-k/n}/(2\sqrt k)$. At $q=k/n$ the shortfall $k-B_n(k/n)$ is half the mean absolute deviation of the binomial and hence at most $\sqrt{k(1-k/n)}/2$. By concavity below $k/n$ and monotonicity above it, $B_n(q)\ge c\min(nq,k)$. If $f(p)=\Pr(\operatorname{Bin}(n-1,p)=k-1)$, the maxima of $pf(p)$ and $p^2f(p)$ are $(k/n)d(n,k)$ and $k(k+1)d(N,k+1)/(nN)$ respectively, by factoring off powers of $p$ and maximizing a binomial point mass. Use $q\le Np/n$ in (3) to get
$$
 e_{k,n}\le\frac{\max\{k d(n,k),(k+1)d(N,k+1)\}}{2cn^2}. \tag{4}
$$
In particular the upward bound is $O_k(n^{-2})$. Equations (2) and (4) give the two-sided result above.

## Summing over all horizons

Stirling's bounds give $d(t,i)\le C\sqrt{t/[i(t-i+1)]}$ for $1\le i\le t$, including $i=t$, and the equivalent $\sqrt{t/[2\pi i(t-i)]}$ if both $i,t-i\to\infty$. It follows from (4) that
$$
 e_{k,n}\le C'\frac{\sqrt k}{n^{3/2}\sqrt{n-k+1}},\qquad
 e_{k,n}\sim\frac{1}{2\sqrt{2\pi}}\frac{\sqrt k}{n^{3/2}\sqrt{n-k}}
 \quad (k,n-k\to\infty).
$$
For the matching lower equivalent in the second assertion, set $q=k/n$ in (3), so $f(q)=d(n,k)$ and $B_n(q)\sim k$. Uniformly for $0\le u=q-p\le q/N$, the log of $f(p)/f(q)$ is
$$
 (k-1)\log(1-u/q)+(n-k)\log(1+u/(1-q)).
$$
Its linear part is $u/q$ and the quadratic remainder is $O(k/n^2+1/(n-k))=o(1)$. Thus the integral is asymptotic to $d(n,k)/2$.

Upon scaling $n=kx$, the sharp equivalent is uniform on compact subintervals of $1<x<\infty$ by the sequential assertion just proved. The first bound controls the excluded portions of the Riemann sum: after multiplication by $\sqrt{k}$ the terms for $0\le n-k\le\epsilon k$ sum to $O(\sqrt\epsilon+k^{-1/2})$, and those for $n\ge Ak$, $A\ge2$, to $O(1/A)$. Since $\int_1^\infty x^{-3/2}(x-1)^{-1/2}\,dx=2$ (substitute $y=\sqrt{1-1/x}$), we obtain
$$
 \sum_{n=k}^\infty e_{k,n}\sim (2\pi k)^{-1/2}.
$$
More precisely, for each fixed $a\ge1$, summing from $n=\lceil ak\rceil$ instead gives an equivalent of $(1-\sqrt{1-1/a})/\sqrt{2\pi k}$ by the same integral.

Each positive step is at most $e_{k,n}v_N\le e_{k,n}$. For a finite horizon $m$ the total absolute variation through $m$ equals $1-v_m$ plus twice the sum of positive steps. The [finite deficit estimates](../near-capacity/growing-rejections.md) bound $1-v_m$ above by $1/(2\sqrt k)$ for every $m$ and below by a positive absolute multiple of $1/\sqrt k$ at $m=2k$. This proves the stated two-sided order for total variation. The result allows the entire positive variation to be zero.

Run `python3 block-check.py` to replay the block simulation, curvature and collision budgets on seven finite fixtures, including $n=k=1$. Run `python3 check.py` for an exact rational check of (3), the maximizations behind (4), and six finite upper and lower enclosures of $e_{k,n}$. The [Lean project](lean/README.md) verifies finite variation accounting. The stochastic comparisons, asymptotic estimates and general monotonicity conjecture have no end-to-end Lean proof in this directory.

Nazeeh Abdul-Hadi selected the exact finite-horizon problem and directed the verification and repository work. Codex derived the bounds and produced the replay artifacts. Separate Codex agents independently reconstructed the block, thinning and variation estimates. This is a partial research result. The [ORdős catalogue](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) listed Problem 58 as open with zero submissions on 3 December 2026. The [related claim](https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/) concerns the fixed-capacity limit.

The [sharp retention theorem](sharp-retention.md) determines exactly which independent thinnings preserve normalized prophet reward at two arbitrary finite horizons.
