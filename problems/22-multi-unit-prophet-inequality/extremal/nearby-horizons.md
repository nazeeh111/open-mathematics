# Using one horizon's optimizer at nearby horizons

The [subsequent proof](../nearby-law/nearby.pdf#page=3) determines the signed leading term for two choices. Each minimizing pair at a sufficiently large horizon $n$ stays strictly below the original ratio exactly for the next five draws. The order bounds in this note hold at every fixed capacity.

Fix $k$ and use the mean-one compact optimizer $H_n$ for horizon $n$. Write $r_t=\operatorname{val}(k,t)$ and $R_t(H_n)$ for the ratio of that same pair evaluated at $t$. Uniformly for integer $n/2\le t\le 2n$ and all sufficiently large $n$,
$$
 0\le R_t(H_n)-r_t\le C_k (t-n)^2/n^2 .
$$
Thus the particular optimizer at $n$ gives an $O_k(n^{-2})$ upper-approximation error for the adjacent optimized value. The two-sided adjacent bound for the numbers $r_t$ alone does not control this cross-evaluation.

## The first forward difference

Write $D_t,P_t$ for the online and prophet rewards of $H_n$, including the escaped mean, and $S_t=D_t-r_nP_t$. Then $S_n=0$. Let $R=n-k$. For each slot row $j$ and rejection count $1\le b\le R$, write $h_b=d_{j+b-1,j}$, $x_b$ for visitation, and $\alpha_b$ for the cutoff (row indices suppressed). With $G$ the compact call, set
$$e_b=G(h_{b+1})-G(h_b)+\alpha_b(h_{b+1}-h_b).$$
The [weighted error identity](increment.md) and the [rejection-mass formula](README.md#the-order-statistic-measures-at-a-compact-optimum) give the exact equality
$$
 R S_{n+1}=\sum_{j,b} b x_b e_b-k(1-r_n).
$$
Indeed the prophet increment is $\mathbb E G(S_{k:n})$, where $S_{k:n}$ is the $k$th largest body draw. The online increment is the root call at the new price.

Here the row sum can be estimated without summing all price-gap errors individually. Take $\alpha_{R+1}=\Pr(Y>h_{R+1})$ at the new price. Successive interior prices increase strictly: in row one the increment is at least the escaped mean, and in each later row it is the integral of survival from its old price to its strictly larger preceding-slot marginal. That integral is positive since the lower price is below the top atom. See the [strict ordering proof](beta-potentials/reverse-endpoint/README.md). All increments are at most $G(0)=1$. The two supporting lines to the convex call at the ends of the price interval imply
$$
 0\le e_b\le (h_{b+1}-h_b)(\alpha_b-\alpha_{b+1})\le\alpha_b-\alpha_{b+1}.
$$
Abel summation and the [cutoff estimate](terminal-survival.md) now give, for every $1\le L\le R$,
$$
 \sum_{b=1}^L b x_b e_b\le \sum_{b=1}^L\alpha_b
 \le C_k\frac{L}{n}(1+\log(n/L)).
$$
The last step uses $\sum_{b\le L}\log(L/b)\le L$. In particular the whole weighted sum is $O_k(1)$, and $|S_{n+1}|=O_k(1/n)$.

One can also discard a small initial segment of chronological time when estimating the constant in this error. For $b\ge R-\epsilon n$, $0<\epsilon<1/4$, all the prices are at least $c_k n$ by the high-tier marginal bound. By the [upper reward-band estimates](upper-band.md) each interval of length one there contains $O_k(1)$ body atoms of mass $O_k(n^{-2})$. The difference of the two cutoffs is bounded by the mass on the closed price interval, even with arbitrary tie splitting. Thus each error is $O_k(n^{-2})$, and these columns contribute $O_k(\epsilon+1/n)$ in total. The sign test still needs the aggregate contribution from intermediate columns.

## Moving several steps

For this same compact law the discrete second differences of both reward sequences have magnitude $O_k(1/n)$ throughout $n/2\le t\le2n$. For the online sequence, the two consecutive increments are calls at consecutive $k$-slot prices. The lower price is at least a constant times $n$ by the [high-tier lower bound](terminal-survival.md) at time $\lfloor n/2\rfloor-1$ and monotonicity thereafter. The prices differ by at most one, and Markov's inequality gives body survival $O_k(1/n)$ between them. Hence the call difference is $O_k(1/n)$.

For the prophet, at any body layer of probability $q$ the magnitude of the discrete curvature is $q^2\Pr(\operatorname{Bin}(t-1,q)=k-1)$. This equals $k(k+1)\Pr(\operatorname{Bin}(t+1,q)=k+1)/(t(t+1))$, at most $O_k(n^{-2})$. Integrating over the body height range of length at most $n$ proves the estimate; escaped reward is affine in time. Starting with $S_n=0$ and the first difference above, summation gives $|S_{n+h}|\le C_k(|h|+h^2)/n$. The prophet is at least $t c\ge c'_k n$ by the [uniform escaped mean bound](finite-limit-error.md). Division by $P_t$, followed by telescoping the [two-sided adjacent value bound](../thinning-variation/README.md), proves the claim for $h\ne0$. At $h=0$ equality holds by construction. The lower bound follows from simultaneous ordinary-law approximation of the compact pair.

In particular one ordinary law can approach the optimal guarantees on an entire block of $o(n)$ neighboring horizons with vanishing maximum additive ratio error as $n\to\infty$: for each $n$ approximate the compact pair simultaneously on that finite block, to ratio error at most $n^{-2}$. This concentration of the cross-evaluation error does not determine its sign relative to the shorter value $r_n$ on advancing one draw.

## A lower bound on the curvature at the minimizing horizon

The preceding absolute bound permits a negative centered second difference of order $1/n$. At the optimizing horizon its negative part is smaller:
$$
 S_{n+1}-2S_n+S_{n-1}\ge -C_k n^{-3/2}.
$$
Here all three evaluations use the same compact pair and the same coefficient $r_n$.

To see this, first bound the change in the centered second difference from one step to the next by $C_k/n^2$ on $3n/4\le t\le5n/4$. For the prophet, the change of its layer curvature is a difference of two binomial point probabilities multiplied by $q^3$, by conditioning on one trial. For each fixed nonnegative index $i$,
$$
 q^3\Pr(\operatorname{Bin}(t-1,q)=i)
 =\frac{(i+1)(i+2)(i+3)}{t(t+1)(t+2)}
   \Pr(\operatorname{Bin}(t+2,q)=i+3).
$$
Treat negative indices as zero. Integration over heights up to $n$ proves the required bound.

For the online reward, prices $d_{t,j}$, $1\le j\le k$, stay above $\rho_k n$ on this time range by the high-tier marginal estimate and monotonicity. Each price step has size in $[0,1]$. Its size changes by $O_k(1/n)$ in one step: the marginal recursion is the difference of calls at the two preceding slot prices (only the first call for $j=1$), and each call varies by $O_k(1/n)$ by the mean bound. The body survival is $O_k(1/n)$ above these prices. On any two successive price intervals its oscillation is $O_k(n^{-2})$, by the macroscopic atom count and mass bounds above; the same bound applies across the maximum and survival vanishes beyond it. Each online second difference is minus the integral of survival over one price step. Comparing two such integrals, the length change costs $O_k(n^{-2})$ and the oscillation costs $O_k(n^{-2})$. This proves the third-difference estimate.

For $1\le h\le n/4$, optimality at the other horizons gives $S_{n\pm h}\ge(r_{n\pm h}-r_n)P_{n\pm h}\ge-C_k h/n$, since the mean is one and the optimized adjacent steps are $O_k(n^{-2})$ there. The sum $S_{n+h}+S_{n-h}-2S_n$ is the weighted sum of the centered second differences at $n+i$, $|i|<h$, with weights $h-|i|$. The weights sum to $h^2$. Replacing each second difference by the one at $n$ costs $O_k(h^3/n^2)$ by the third-difference bound. Dividing by $h^2$ and taking $h=\lfloor\sqrt n\rfloor$ proves the claim.

Equivalently, at the short optimizer the single-step decrease of the online marginal cannot exceed $r_n$ times the single-step decrease of the prophet marginal by more than $C_k n^{-3/2}$. This still permits either sign for the forward slack $S_{n+1}$.

Run `python3 curvature-check.py` to check the binomial curvature and centered summation formulas on rational layers. The uniform estimates use the written arguments above.

## The backward same-law gap has exact order

At the shorter evaluation $t=n-1$, the positive excess over the **long** value satisfies
$$
 R_{n-1}(H_n)-r_n=\Theta_k(n^{-2}).
$$
In particular the adjacent same-law error bound cannot be improved to little-oh on both sides of the optimizing horizon. The reoptimized value $r_{n-1}$ can be smaller than this same-law evaluation.

To prove the lower bound, use the [reverse identity](beta-potentials/reverse-endpoint/README.md):
$$ nS_{n-1}=\sum_s (t_s-1)x_s e_s^- ,$$
where the nonnegative error is calculated by supporting the call at the current price and evaluating at the preceding price in the same slot row. Take the one-slot states with prices $y_l=D_{n-k-l,1}$ in the [isolated upper band](upper-band.md), for $\epsilon n/2\le l\le\epsilon n$. Choose $\epsilon>0$ small enough that $y_{l+1}$ is also in that band. These states have $t_s-1=n-k-l=\Theta_k(n)$, and visitation $x_s=\Theta_k(1)$ by the word count in that proof. The body mass at $y_l$ is $\Theta_k(n^{-2})$. With $q_l=\Pr(Y\ge y_l)$, its quantile bin is $[q_{l-1},q_l]$, both endpoints of order $1/n$ here. There is only one state at $y_l$, so its acceptance cutoff $\alpha_l$ equals the beta mean conditional on this bin. The beta density is between fixed positive multiples of $n$ there, giving $q_l-\alpha_l\ge c_k(q_l-q_{l-1})\ge c'_k/n^2$.

The open interval from $y_{l+1}$ to $y_l$ has constant body survival $q_l$. The reverse error is exactly $(y_l-y_{l+1})(q_l-\alpha_l)$, with price gap at least the escaped mean, bounded below. These $\Theta_k(n)$ terms alone imply $nS_{n-1}\ge c''_k>0$. The two-sided bound on $|S_{n-1}|$ above supplies the upper estimate, and $P_{n-1}=\Theta_k(n)$ completes the proof. This shows where a positive contribution of the full adjacent order occurs, while leaving the forward sign undetermined by these estimates alone.
