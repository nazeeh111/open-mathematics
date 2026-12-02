# A two-sided error bound for each fixed capacity

Normalize the compact optimizer at horizon $N>k$ by $\mathbb E Y+c_N=1$. For every fixed $k$ there is a constant $b_k>0$ such that $c_N\ge b_k$ for all sufficiently large $N$, uniformly over all compact optimizers. This gives a reverse comparison to the [one-sided thinning estimate](../thinning.md). Writing $v_*=\lim_T\mathrm{val}(k,T)$, for every $n\ge k$,
$$
v_*-\frac{k+1}{2n}\ \le\ \mathrm{val}(k,n)
\ \le\ \frac{v_*+k/(n b_k)}{1-(k-1)/n}.
$$
In particular the error is $O_k(1/n)$ in both directions. This bounds the distance to the limit; it does not fix the adjacent sign.

**The escaped mean stays positive uniformly.** Use an optimal full quantile flow at the compact optimizer, available by the [stationarity result](README.md). Write $r=\mathrm{val}(k,N)$, $p=\Pr(Y>0)$, and $m=N-k$. Total forced-state visitation mass is
$$F=rN\Pr(\operatorname{Bin}(N-1,p)<k).$$
A path entering the forced boundary visits at most $k$ forced states and is live up to and including the last stage. Thus every stage has live probability at least $F/k$. The zero-atom identity and the monotone binomial coupling give $F/k\ge N(1-r)/m\ge1-r$.

Let $d_i=D_{i,1}$ for $0\le i\le m$, $G(d)=c_N+\mathbb E(Y-d)^+$, and $S(d)=\Pr(Y>d)$. At an arrival with $i$ future observations every live state has a Bellman threshold at most $d_i$. The full flow is a best response for the compact body and selects observations strictly above that threshold. Its conditional selection probability at each such live state is therefore at least $S(d_i)$. Summing just the last $m$ arrivals out of the $k$ expected selections gives
$$\sum_{i=0}^{m-1}S(d_i)\le k/(1-r).$$
Since $d_{i+1}=d_i+G(d_i)$, one also has $G(d_{i+1})\ge(1-S(d_i))G(d_i)$. The maximum body atom is $d_m$, hence $G(d_m)=c_N$, while $G(0)=1$. Multiplication and $\log(1-z)\ge-z/(1-p)$ for $0\le z\le p<1$ give the finite estimate
$$ c_N\ge\exp[-k/((1-p)(1-r))].$$
The [positive-frequency proof](positive-frequency.md) gives $p\to0$ and $r\le1-d_k$ uniformly for $N\ge4k$, with the explicit choice $d_k=4^{-2k}/[512(k!)^2]$. For all sufficiently large $N$ one can thus take $b_k=\exp(-2k/d_k)$. No useful numerical size is asserted for this conservative constant.

**Comparing a horizon to its multiples.** Take $N=Ln>1$ iid ordinary draws with mean $\mu>0$, and group them into $n$ consecutive blocks of size $L$. The block maxima form an admissible short law. A long policy can replicate the acceptance decisions of an optimal short threshold policy: within a block, take the first value meeting its current acceptance threshold, or reject the whole block if none does. Include the tie convention of the short Bellman policy, which may use deterministic weak thresholds for nonnegative rewards. The block is selected precisely when its maximum would be selected. After a selection, the expected sum of subsequent values in its block is at most $(L-1)\mu$, conditional on its location and past. Only subsequent values can exceed its reward, since earlier ones fell below the threshold. At most $k$ blocks are selected. Consequently the short online optimum is at most the long online optimum plus $k(L-1)\mu$.

For the prophet, label tied observations at random so the positions of the global ranks form a uniform permutation conditional on the sorted values. Each of the global top $k$ values survives in the list of block maxima unless a higher rank occupies the same block. Its conditional probability of loss is at most $(k-1)(L-1)/(N-1)$ by the union bound. Every surviving global top value counts in the short top $k$. If $P_N$ is the long prophet reward and $R_N$ the long law's ratio, the short infimum thus obeys
$$\mathrm{val}(k,n)\le
\frac{R_N+k(L-1)\mu/P_N}{1-(k-1)(L-1)/(N-1)}.$$
Use at each $N$ a normalized ordinary sequence realizing a compact optimizer with $c_N\ge b_k$. Its prophet reward tends to $P_{N,k}(Y)+Nc_N\ge Nb_k$. First take that sequence's limit at fixed $N$, then send $L$ to infinity. This gives the upper inequality in the statement, and the thinning estimate gives the lower one. All these comparisons use an optimizer sequence whose law may depend on the horizon.

**Growth of the positive body rewards.** A policy that selects the last $k$ observations earns compact reward $Nc_N+k(1-c_N)$. The compact prophet is at most $N$ under mean-one normalization. Thus $c_N+(k/N)(1-c_N)\le v_N$, giving $1-c_N\ge d_k$ for $N\ge4k$. The maximum-atom identity and $c_N\le G(d)\le1$ show that $(N-k)c_N\le \max\operatorname{supp}(Y)\le N-k$. Combining these estimates with $Np_N\sim\log N$, uniformly over choices of optimizer, yields
$$
\max\operatorname{supp}(Y)=\Theta_k(N),\qquad
\mathbb E[Y\mid Y>0]=\Theta_k(N/\log N).
$$
In particular, a single conditional positive body shape with finite maximum-to-mean ratio cannot produce exact compact optimizers at arbitrarily large horizons solely by changing its positivity, escaped mean, and reward scale.
