# Moving part of the highest body atom to compare adjacent horizons

Fix $1\le k<n$, $N=n+1$, and $r=\operatorname{val}(k,n)$. Start with the [unique short compact optimizer](../uniqueness.md), normalized by $\mathbb EY+c=1$. Write $D_t$ and $P_t$ for its compact online and prophet rewards at capacity $k$, **including** escaped mean in both. Set $\Delta=D_N-rP_N$. The direct same-law test needs $\Delta\le0$. The construction below gives a **strictly positive allowance**: there is an explicitly computable $b>0$ such that $\Delta\le b$ also suffices for the required comparison.

Let $M=\max\operatorname{supp}Y$, $m=\Pr(Y=M)>0$, and $G(x)=c+\mathbb E(Y-x)^+$. For $0<h\le c$ move probability $e\in[0,m]$ from $M$ to $M+h$ and reduce the escaped mean by $he$. This keeps total mean one. For $x\le M$ the call $G$ is unchanged; above $M+h$ it decreases by $he$. All short-horizon thresholds lie at most at $M$ among the relevant states, by the [maximum-atom identity](../README.md#the-maximum-body-atom-identifies-the-horizon). Backward induction therefore preserves every short reachable online value, including forced and exhausted boundaries. For either $t=n$ or $t=N$, the perturbed prophet reward is exactly
$$
 P_t-h L_t(e),\qquad
 L_t(e)=te-\mathbb E\min\{k,\operatorname{Bin}(t,e)\}
 =\mathbb E(\operatorname{Bin}(t,e)-k)^+ .
$$
Indeed $B_{t,k}(e)$ contributes on the extra height interval while escaped mean decreases by $he$ per draw. Also $L_t(e)\le {t\choose k+1}e^{k+1}$, since $(s-k)^+\le {s\choose k+1}$ on integer counts and each specified $(k+1)$-subset consists entirely of hits with probability $e^{k+1}$.

## Exact online response at the longer horizon

After at least one rejection the longer process is in a short reachable state. The only remaining states whose online values can change are those reached with all prior draws accepted. For $j=1,\ldots,k$ remaining slots on that path, write $u_j$ for the decrease in value and $\theta_j=d_{n-k+j,j}$ for the original threshold, where $d_{t,j}=D_{t,j}-D_{t,j-1}$ uses both indices. The reject successor is unchanged. At $j=1$ its threshold is $D_{n-k+1,1}=M+c$, since $D_{n-k,1}=M$. Hence $u_1=he$. For $j\ge2$ one has $\theta_j<M$. To see this, use the [clamp recursion](../uniqueness.md) starting from zero: if $d_{t,j}<M$ then the next clamped integrand is at most $M$ and equals $d_{t,j}<M$ at the body's zero atom. This induction works even for $j=2$ whose upper threshold may exceed $M$.

The accept successor loses $u_{j-1}$, so the new threshold is $\theta_j+u_{j-1}$. Denoting perturbed survival by $S'$, the unchanged reject successor and unchanged call at $\theta_j$ give
$$
 u_j = \int_{\theta_j}^{\theta_j+u_{j-1}} S'(x)\,dx .
$$
Since the new upper atom has mass $e$ for $e>0$, induction gives $he^j\le u_j\le he$ for every $0<h\le c$. In the induction the integration interval ends at most at $M+h$. In particular, with $h=c$ the longer trial slack decreases by at least $c e^k[1-r{N\choose k+1}e]$.

There is also a height for which the response is exactly linear in the transferred probability. For each $2\le j\le k$, let $a_j$ be the smallest body atom strictly above $\theta_j$. Choose
$$
 h=\min\bigl(\{c\}\cup\{a_j-\theta_j:2\le j\le k\}\bigr)>0,\qquad
 \eta=\prod_{j=2}^k \Pr(Y>\theta_j)>0 .
$$
Every integration interval now ends at or below $a_j\le M$. On its interior $S'$ equals the original right-hand survival at $\theta_j$. This proves the exact formula $u_k=he\eta$ for *all* $0\le e\le m$, with empty product one for $k=1$.

It follows that
$$
 b=h\max_{0\le e\le m}\{\eta e-rL_N(e)\}>0,\qquad
 \Delta\le b\quad\Longrightarrow\quad \operatorname{val}(k,N)\le r .
$$
The strict version with $\Delta<b$ gives strict decrease. The perturbed pair is realizable by ordinary laws at both horizons via the [rare-draw approximation](../../compact.md). Positivity follows since $L_N(e)=O(e^{k+1})$. The maximization is scalar: $L'_N(e)=N\Pr(\operatorname{Bin}(N-1,e)\ge k)$, so one uses its unique solution of $rL'_N(e)=\eta$ if it lies inside $(0,m)$, and otherwise uses $m$. This criterion still requires a bound on $\Delta$ for the actual short optimizer.

## Behavior when a small weight is placed on the additional draw

For mean-one ordinary laws $F$ let $S_t(F)=D_t(F)-rP_t(F)$, and set
$$
 J(s)=\inf_F\{(1-s)S_n(F)+sS_N(F)\},\qquad 0\le s\le1 .
$$
This is an unnormalized trial slack at the fixed ratio $r$. In particular $J(0)=0$, and $J(1)$ has the sign of $\operatorname{val}(k,N)-r$, since $1\le P_N(F)\le N$. The function is concave as an infimum of affine functions. Its right derivative at zero is $\Delta$. Indeed the short optimizing sequence shows $J(s)\le s\Delta$. Conversely, as $s\downarrow0$ take laws within $s^2$ of the infimum. Since $S_n\ge0$ and both slacks are bounded, $S_n$ tends to zero. These laws approach the short infimum and by [uniqueness and convergence](../uniqueness.md) their $S_N$ tends to $\Delta$. Dividing by $s$ and discarding the nonnegative short term gives the opposite derivative bound.

The trial line has a quantitative error. The same tail move gives
$$
 s\Delta-J(s)\ge h\{s\eta e-r[(1-s)L_n(e)+s L_N(e)]\}.
$$
For sufficiently small $s>0$ take $e=(s\eta/(2r{N\choose k+1}))^{1/k}\le m$. The right side is then at least $hs\eta e/2$. Thus the difference from the tangent is bounded below by a positive constant times $s^{1+1/k}$. For $k>1$ there can be no quadratic upper bound on that difference near zero. The endpoint sign at $s=1$ remains the unresolved comparison.

## A separation depending only on the two integer parameters

Let $\rho=D_N/P_N$ be the limiting longer ratio of the short minimizing sequence. There is a gap from $\rho$ to the longer infimum that can be bounded *before computing the short optimizer*. Set
$$
 e_0=\frac{1}{2(k+1){N\choose k+1}},\qquad
 g_{k,n}=\frac{e_0^k}{4N(n-k)6^n}.
$$
Then
$$
 \rho-\operatorname{val}(k,N)\ \ge\ \frac{c e_0^k}{2N}\ \ge\ g_{k,n}>0.
$$
Consequently a violation of the conjecture requires $\rho>r+g_{k,n}$.

To establish feasibility of $e_0$, use any optimal full flow for the short horizon. At its unique largest interior threshold $M$ let $x$ be the visiting probability. The uniqueness of this state follows since every threshold with at least two slots is below $M$ by the clamp argument, and the one-slot thresholds strictly increase with remaining time. The [tangent slope on the highest positive body gap](../README.md#complementary-slackness-at-each-body-gap) subtracts just this state from the total live mass $rn$, giving
$$
 x=rn\Pr(\operatorname{Bin}(n-1,m)\ge k)\le rn{n-1\choose k}m^k .
$$
On the other hand, $k-1$ initial draws equal to $M$ must all be selected because their thresholds are strictly smaller. These draws reach the largest-threshold state, so $x\ge m^{k-1}$, including $x=1$ at $k=1$. Thus $m\ge1/[rn{n-1\choose k}]\ge e_0$, using $n{n-1\choose k}=(k+1){n\choose k+1}$. Apply the $h=c$ move at $e=e_0$ with trial ratio $\rho\le1$ in place of $r$. The original long slack is zero, and the perturbed long slack is at most $-ce_0^k/2$. The perturbed long prophet is positive and at most $N$ by mean normalization, proving the first bound.

For the explicit second bound let $z=\Pr(Y=0)$, $d_i=D_{i,1}$, so $d_0=0$, $d_{i+1}=d_i+G(d_i)$. Since the downward call slope has magnitude at most $1-z$ on the nonnegative axis, $G(d_{i+1})\ge zG(d_i)$. Hence $c=G(d_{n-k})\ge z^{n-k}G(0)=z^{n-k}$. The [zero-atom identity](../README.md#zero-mass-is-determined-by-the-value) gives
$$
 (n-k)\Pr(\operatorname{Bin}(n,1-z)<k)=k(1/r-1)\ge 3^{-n}/2 .
$$
For the inequality, take the ordinary uniform law on $\{0,1,2\}$. On seeing an initial one, accepting loses at least one when all remaining draws are twos, and rejecting loses one when all are zero. Thus every policy has expected regret at least $3^{-n}$ against a prophet worth at most $2k$. Finally the displayed binomial tail is at most $2^n z^{n-k+1}$, by bounding each term and summing the binomial coefficients. Therefore $c\ge z^{n-k}\ge1/[2(n-k)6^n]$. At fixed $k$ the earlier [uniform lower bound on escaped mean](../finite-limit-error.md) gives the stronger eventual separation $\rho-\operatorname{val}(k,N)\ge C_k n^{-1-k(k+1)}$ for some $C_k>0$.

The [Lean 4 verification](lean/README.md) covers the binomial overflow identity, its factorial-moment bound, and the algebraic slack improvement from the online-loss recurrence. The Bellman construction, mass estimates and mixed-horizon argument are established in the written proof.
