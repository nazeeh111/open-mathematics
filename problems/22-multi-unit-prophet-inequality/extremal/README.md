# Stationarity at a worst-case compact law

Fix $1\le k<n$ and write $r=\mathrm{val}(k,n)$. The [compact formulation](../compact.md) attains $r$ at a bounded finite-support body law $Y$ and escaped mean $c\ge0$. Its online values are
$$
D_{0,j}=D_{t,0}=0,\qquad
D_{t+1,j}=D_{t,j}+C_Y(D_{t,j}-D_{t,j-1})+c,\qquad
C_Y(d)=\mathbb E(Y-d)^+
$$
for $j>0$. Its prophet benchmark is $P_{n,k}(Y)+nc$. It can be approximated at any fixed set of horizons by a single sequence of ordinary laws with probabilities tending to zero on the large exceptional observation.

## The escaped mean and the atom at zero

**No ordinary law attains $r$.** First, $r<1$. For an iid law with support $\{0,1,2\}$ and positive masses on all three values, condition on seeing $1$ first. Acceptance loses at least one relative to the prophet when at least $k$ later draws are twos. Rejection loses at least one when all later draws are zero. Both events have positive conditional probability, independently of the initial decision. Thus every policy has a strictly positive expected loss.

Now take any nonconstant ordinary law $X$. Choose $d$ strictly above every Bellman threshold at horizon $n$ and strictly below the essential supremum of $X$. This is possible for an unbounded law because all thresholds are finite. For a bounded nonconstant law with essential supremum $M$, the marginal values are bounded above by $V_{t,1}$ by [Bellman interlacing](../thinning.md). In turn $V_{t,1}\le \mathbb E\max_{i\le t} X_i<M$ for $t\ge1$, since with positive probability all $t$ values fall below some $M-\varepsilon$. The time-zero thresholds are zero.

Independently conditional on each draw $X=x>d$, replace it by $d$ or $2x-d$ with equal probability. Keep the other draws. The resulting iid law has the same mean and the same call expectation $\mathbb E(X-b)^+$ for every threshold $b\le d$. The original Bellman recurrence therefore gives the same online value for this new law. Conditional Jensen gives a weak increase in the expected prophet value, since the top-$k$ sum is a maximum of linear functions. To see strict increase, condition on an original vector all of whose coordinates exceed $d$, an event of positive probability. Fix a maximizing $k$-subset of the original vector. Its conditional expected sum is unchanged. There is positive conditional probability that one coordinate in this subset is replaced by $d$ and one coordinate outside it is replaced by a number strictly greater than $d$. The new top-$k$ sum then strictly exceeds the sum on the fixed subset. Thus the prophet value strictly increases and the ratio strictly decreases. Constant laws have ratio one, so they cannot attain $r$ either.

**Every compact optimizer has $c>0$, and its body has positive mass at zero.** If $c=0$, the compact optimizer would be an attaining ordinary law. For the second claim, let $\ell=\min\operatorname{supp}(Y)$. Replacing the body by $Y-\ell$ with $c$ fixed subtracts $k\ell$ from both the online and prophet values at horizon $n$. For the online identity, one can use finite-horizon Bellman induction: at state $(t,j)$ the value difference is $\min(t,j)\ell$. If $j<t$, then the continuation differences after a rejection and after an acceptance plus its immediate reward both equal $j\ell$. If $j\ge t$, all remaining draws fit, and accepting weakly dominates rejecting, giving difference $t\ell$. The added $c$ in the Bellman update is unchanged. The shifted pair is itself approachable by ordinary laws with a rare exceptional observation, so its ratio is at least $r$. If $\ell>0$ the shift strictly lowers the ratio because $r<1$ and the denominator after shifting remains positive. Hence $\ell=0$. The optimizer also has a positive body atom, since a zero body with escaped mean alone gives $D_{n,k}=nc$ and ratio one.

## Complementary slackness at each body gap

Fix **any** optimal distribution $\pi$ in the [ordered-cut word game](../ordered-cuts/README.md), and write $x_s$ for the mass visiting state $s$ and $y_s$ for its selection mass. A live state has at least one slot. For a live state with $t$ draws and $j$ slots remaining use its threshold $d_s=D_{t-1,j}-D_{t-1,j-1}$. This is zero on the forced-selection boundary. The Bellman marginal interlacing holds for the compact recurrence as well: in the notation of the [ordinary proof](../thinning.md), use $C_Y(d)+c$ on finite thresholds and assign zero at the formal $+\infty$ boundary. Monotonicity of this function and of $d+C_Y(d)+c$ gives the same adjacent inequalities for the finite marginals.

Write $I_z$ for the ordered cut consisting of exhausted states and live states with $d_s\ge z$. At a finite positive height $z$ the body layer is $q(z)=\Pr(Y>z)$, and the cut payoff is
$$
L_{I_z}(q)=\sum_{s\in I_z}y_s+q\sum_{s\notin I_z}x_s.
$$
The live terms integrate to $y_sd_s+x_s C_Y(d_s)$. Adding $c x_s$ gives the state decrement of the compact Bellman potential. Summing by flow conservation therefore gives the exact identity
$$
0=D_{n,k}-r[P_{n,k}(Y)+nc]
=\int_0^\infty \bigl[L_{I_z}(q(z))-r B_n(q(z))\bigr]\,dz
  +c\left(\sum_{s\ \mathrm{live}}x_s-rn\right).
$$
Each integrand is nonnegative by feasibility of the optimal word distribution. The last parenthesis is nonnegative as well. The cut consisting of just the exhausted states has zero intercept and slope $\sum_{s\ \mathrm{live}}x_s$, and $B_n(q)/q\to n$ as $q\downarrow0$.

Since $c>0$, equality forces
$$
\boxed{\mathbb E_\pi t_k(W)=\sum_{s\ \mathrm{live}}x_s=rn.}
$$
Here $t_k(W)$ is the one-based position of the last selection. The count includes the state just before selecting at that position. Visits after the last selection are exhausted and are excluded. In particular, the same exact expected final selection time holds for every optimal word distribution.

The integral vanishes pointwise almost everywhere. On a positive body gap with constant layer $0<q<1$, take any cut $I_z$ that persists on a positive-length subinterval. Its affine payoff is tangent to $rB_n$ at $q$: the slack is nonnegative on the whole layer interval $[0,1]$ and zero at this interior point. Thus
$$
\sum_{s\notin I_z}x_s=rB_n'(q)=rn\Pr(\operatorname{Bin}(n-1,q)<k),
$$
$$
\sum_{s\in I_z}y_s=r[B_n(q)-qB_n'(q)]
 = rk\Pr(\operatorname{Bin}(n,q)>k).
$$
The last identity subtracts $\mathbb E[\operatorname{Bin}(n,q)\,\mathbf1_{\{\operatorname{Bin}(n,q)\le k\}}]$ from the capped binomial mean.

No visited live state has threshold strictly inside a body gap. When the height passes such a threshold, the cut slope increases by the total visiting mass of the states removed. The slopes on both sides must equal $rB_n'(q)$. There are also no visited live states with threshold above the largest body atom. At almost every height above that atom the layer is $q=0$ and the cut has zero intercept. Feasibility as $q\downarrow0$ then gives slope at least $rn$, which already equals the total live mass. Thus every live state still in the cut at that height, with threshold at least the height, has zero visiting mass.

In the reverse direction every positive body atom is a threshold of positive visiting mass. As the height crosses an atom $a>0$, the layers change from $q_-=\Pr(Y\ge a)$ to $q_+=\Pr(Y>a)$. The slope strictly increases because $B_n'$ is strictly decreasing on $(0,1)$ for $k<n$. At the top atom use the slope $rn=rB_n'(0)$ above it. These statements give the exact mass identities
$$
\begin{aligned}
\sum_{s:\,d_s=a}x_s
 &= r\bigl[B_n'(q_+)-B_n'(q_-)\bigr],\\
\sum_{s:\,d_s=a}y_s
 &= r\bigl[(B_n(q_-)-q_-B_n'(q_-))-(B_n(q_+)-q_+B_n'(q_+))\bigr].
\end{aligned}
$$
Both sums are over live states. At the top atom the intercept on the upper side is zero by the $q=0$ calculation. The escaped mean itself supplies the live-mass identity through the $q\downarrow0$ limit.

## The same-law adjacent increment

For one choice this transfer is [strict at every starting horizon above one](single-unit-transfer/). For two choices [Theorem 1.3](../nearby-law/nearby.pdf#page=3) gives strictness at all sufficiently large starting horizons. In fact the same optimizer has ratio below the starting infimum exactly at the next five horizons.

Let $S_{k:n}$ be the $k$th largest of $n$ body draws, and take the fresh body draw $Y'$ independently. At the same compact pair $(Y,c)$ the two adjacent increments are exactly
$$
\begin{aligned}
D_{n+1,k}-D_{n,k}
  &=c+C_Y(D_{n,k}-D_{n,k-1}),\\
[P_{n+1,k}(Y)+(n+1)c]-[P_{n,k}(Y)+nc]
  &=c+\mathbb E(Y'-S_{k:n})^+.
\end{aligned}
$$
The first line is Bellman recursion. The second uses the pointwise top-$k$ gain of the additional draw and the escaped contribution $nc$ at horizon $n$. Equivalently,
$$
\mathbb E(Y'-S_{k:n})^+
 =\int_0^\infty q(z)\Pr(\operatorname{Bin}(n,q(z))<k)\,dz .
$$
Independence gives the probability that the new draw exceeds the level and fewer than $k$ old draws do.

Because the compact pair attains $D_{n,k}/[P_{n,k}(Y)+nc]=r$, its longer ratio is at most $r$ precisely when
$$
c+C_Y(D_{n,k}-D_{n,k-1})
 \ \le\ r\left[c+\mathbb E(Y'-S_{k:n})^+\right].
$$
One compact optimizer satisfying this inequality would establish the adjacent comparison, by realizing its longer ratio as a limit of ordinary laws. The exact stationarity identities above apply to thresholds at the shorter horizon. The new initial threshold $D_{n,k}-D_{n,k-1}$ is an additional quantity, and this fixed-optimizer sign is a stronger question than the [comparison of separate infima](../uniform-lower-bound/). The general fixed-optimizer sign remains unresolved here.

The slope identity also rewrites the increment condition entirely in terms of the shorter flow and the new threshold. Expanding the binomial tail by the last Bernoulli trial gives
$$
\Pr(\operatorname{Bin}(n,q)<k)
=\Pr(\operatorname{Bin}(n-1,q)<k)-q\Pr(\operatorname{Bin}(n-1,q)=k-1).
$$
Integrating the first term against $rq(z)\,dz$ uses the tangent slopes and gives $n^{-1}\sum_{s\ \mathrm{live}}x_s C_Y(d_s)$. The escaped part satisfies $rc=n^{-1}\sum_{s\ \mathrm{live}}x_s c$. Thus the desired inequality is equivalent to
$$
\frac1n\sum_{s\ \mathrm{live}}x_s[c+C_Y(d_s)]
   -[c+C_Y(D_{n,k}-D_{n,k-1})]
\ \ge\
r\int_0^\infty q(z)^2\Pr(\operatorname{Bin}(n-1,q(z))=k-1)\,dz.
$$

## The order-statistic measures at a compact optimum

Let $S_{k:t}$ denote the $k$th largest among $t$ iid body draws, and put $m=n-k>0$. The atom equations can be stated without referring to individual gaps:
$$
\sum_{s\ \mathrm{live}} x_s\delta_{d_s}=rn\,\mathcal L(S_{k:n-1}),\qquad
\sum_{s\ \mathrm{live}} y_s\delta_{d_s}
  =rk\,\mathcal L(S_{k+1:n})+(1-r)k\delta_0 .
$$
Indeed the equations above give all positive atoms. Total masses on the left are $rn$ and $k$, respectively, determining the remainder at zero. If $f$ is a nonincreasing upper quantile function of $Y$, then $S_{k:n-1}$ has the law of $f(U)$ for $U\sim\mathrm{Beta}(k,m)$. The laws of $S_{k+1:n}$ and $S_{k:n}$ come from tilting this beta density by $nu/k$ and $n(1-u)/m$, respectively. These follow directly from the uniform order-statistic density $u^{k-1}(1-u)^{m-1}/\mathrm B(k,m)$, with its expectation $k/n$. Consequently,
$$
\sum_{s\ \mathrm{live}}(x_s-y_s)\delta_{d_s}+(1-r)k\delta_0
   =rm\,\mathcal L(S_{k:n}).
$$
Integrating $G(d)=c+C_Y(d)$ gives the following finite test at a short optimizer:
$$
m G(D_{n,k}-D_{n,k-1})
\ \le\ \sum_{s\ \mathrm{live}}(x_s-y_s)G(d_s)+(1-r)k G(0).
$$
It is equivalent to nonincrease of the ratio for this one compact pair. The right side uses the shorter policy's rejection masses and a compensation at zero; it contains no numerical integration over laws. A universal proof would suffice to check this sign at one optimizing pair per horizon. The identities do not supply that last inequality.

## Zero mass is determined by the value

For all interior states the compact threshold is strictly positive. In such a state $u=t-1\ge j\ge1$. By time monotonicity of the marginal, $D_{u,j}-D_{u,j-1}\ge D_{j,j}-D_{j,j-1}$. At horizon $j$, taking all observations gives $D_{j,j}=j(\mathbb E Y+c)$, whereas $D_{j,j-1}\le P_{j,j-1}(Y)+jc$ by ordinary-law approximation (for $j=1$ use $D_{1,0}=0$ directly). Thus the marginal is at least $\mathbb E\min(Y_1,\ldots,Y_j)>0$, because the finite body has a positive atom. It follows that live states of threshold zero are all forced selections, with $y_s=x_s$. There is no rejection mass at zero in the left-hand sum of the last order-statistic identity. Writing $p=\Pr(Y>0)$ gives
$$
(1-r)k=r(n-k)\Pr(\operatorname{Bin}(n,p)<k),\qquad
\boxed{\displaystyle r=\frac{k}{k+(n-k)\Pr(\operatorname{Bin}(n,p)<k)}.}
$$
The binomial tail is strictly decreasing for $0<p<1$. Consequently **all compact optimizers have the same zero-atom probability** at a fixed capacity and horizon. Obtaining that probability without optimizing is still necessary to evaluate this expression. For $k=1,n=2$, the normalized body has mass $p=2-\sqrt2$ at one and escaped mean $1-p$; the formula gives $(2+\sqrt2)/4$.

There exists an optimal flow visiting every interior state with positive probability. Take an optimal flow in the [full quantile program](../characterization.md) and force full capacity after the final permitted rejection. Its cut constraints include those of the word game, so the live-mass identity applies. Its true top-layer coverage divided by $q$ tends at $q\downarrow0$ to the visiting mass of states with positive selection mass. This limit must be at least $rn$, which is already the entire live mass. Thus at every visited live state the selection probability is positive. Also the full quantile policy is a Bellman best response on the compact optimizer: the nonnegative difference between its Bellman upper cut and the sum of the per-state minima has zero integral in the body and zero escaped contribution. At a visited interior state any policy that accepts body zeros would incur positive Bellman loss there, by strict positivity of the threshold and the zero atom. Thus rejection also has positive probability. Induction from the initial state visits the entire rectangle. In particular the support of each optimal body is exactly zero together with the distinct reachable interior Bellman thresholds.

A proposed transfer that thins a short body and spreads it to adjacent long thresholds can fail even after taking the largest prophet expectation compatible with the longer Bellman data. The [exact counterexample](compaction/README.md) isolates the role of short-horizon optimality in this approach.

## The maximum body atom identifies the horizon

The largest interior threshold for a fixed compact pair is at the state after $k-1$ selections and no rejections: moving toward more selections or fewer rejections weakly raises the threshold by interlacing. At that corner one slot remains, and the threshold is $D_{n-k,1}$. Full visitation and the support characterization above therefore give
$$\max\operatorname{supp}(Y)=D_{n-k,1}.$$
For a fixed compact pair with $c>0$, the sequence $D_{t,1}$ increases strictly in $t$ because each increment is at least $c$. Hence **no compact pair can minimize the value at two distinct horizons for the same capacity** when both horizons exceed the capacity. This also shows that if the same-pair increment test gives a weak decrease at a short optimizer, the comparison of the two *optimized* values is strict. Were they equal, the short compact pair would attain the longer value, contradicting the maximum-atom identity. The pair remains an admissible compact parameter there, since the support and atom bounds in the compact formulation increase with the horizon.

The [binwise certificate](beta-certificate.md) gives sufficient as well as necessary tests. The [Lean check](lean/README.md) verifies the capped-binomial polynomial identity. The [review record](review.md) gives the formal scope and replay instructions.
