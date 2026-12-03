# Deleting one draw at a longer-horizon optimizer

Fix $N>k\ge1$ and let $r=\operatorname{val}(k,N)$. At the normalized compact optimizer $(Y,c)$ for $N$ draws, the ratio with one fewer draw is **strictly greater than $r$**. The identity below gives its excess as a sum of nonnegative terms. It compares two evaluations of the same compact pair. Optimizing again at $N-1$ can lower the shorter ratio, and the resulting comparison of infima remains open.

## An exact excess formula

Write $P_t$ for the compact prophet reward with $k$ slots and $D_{t,j}$ for the compact online reward with $j$ slots. The pair has finite body $Y$, escaped mean $c>0$, and call function $G(b)=c+\mathbb E(Y-b)^+$. Set $D_{0,j}=D_{t,0}=0$, $d_{t,j}=D_{t,j}-D_{t,j-1}$ for $j>0$, $g_{t,j}=D_{t,j}-D_{t-1,j}$ for $t>0$, and $S_t=D_{t,k}-rP_t$. The Bellman recursion gives $g_{t,j}=G(d_{t-1,j})$ for $j>0$. For $j\ge t$ all observations fit.

Use any optimal full-coverage quantile flow forced to fill capacity when all remaining observations fit. Denote a live state by $s=(t,j)$, with $t$ draws and $j>0$ slots left. Let $x_s$ be its visitation probability and $\alpha_s$ its conditional acceptance probability when visited. This flow is Bellman-optimal on the compact pair, as shown by the [stationarity and support identities](../../README.md). In particular $-\alpha_s$ is a subgradient of $G$ at $d_{t-1,j}$, since an optimal cutoff can randomize on ties.

For $t\ge2$ define
$$
 e_s=G(d_{t-2,j})-G(d_{t-1,j})-\alpha_s(d_{t-1,j}-d_{t-2,j})\ge0.
$$
Then
$$
 N S_{N-1}=\sum_{s:\ t\ge2,\ j>0} (t-1)x_s e_s. \tag{1}
$$

**Proof.** Let $B_N(q)=\mathbb E\min(k,\operatorname{Bin}(N,q))$ and $q(z)=\Pr(Y>z)$. The tangent slope at each positive body layer equals the visiting mass of thresholds below its height:
$$
 \sum_{s:\ d_{t-1,j}<z}x_s=r B_N'(q(z)),\qquad \sum_s x_s=rN .
$$
The first identity is needed only where $q(z)>0$ and away from the finitely many atoms. These sums are over live states. Multiply the first equality by $q(z)$ and integrate over $z>0$. Since $B_N'(q)=N\Pr(\operatorname{Bin}(N-1,q)<k)$, the right side divided by $N$ equals $r$ times the increment in the body prophet reward from adding the last observation. Adding $c\sum_s x_s=rNc$ accounts for the escaped part. Thus
$$
 rN(P_N-P_{N-1})=\sum_s x_s g_{t,j}.
$$
Using $S_N=0$ gives $NS_{N-1}=\sum_s x_s g_{t,j}-Ng_{N,k}$.

On the other hand $d_{t-1,j}-d_{t-2,j}=g_{t-1,j}-g_{t-1,j-1}$. Substitution gives
$$
 e_s=(1-\alpha_s)g_{t-1,j}+\alpha_s g_{t-1,j-1}-g_{t,j}.
$$
The first two terms average the successor marginal. Assign zero marginal and zero error to exhausted states. If $m_t$ is the unconditional average of $g_{t,j}$ in the layer with $t$ draws left, then $\sum_{s\text{ in layer }t}x_s e_s=m_{t-1}-m_t$. Summing with weight $t-1$ yields $\sum_{t=1}^N m_t-Nm_N$, as required.

**Strictness.** Put $R=N-k$, $M=\max Y=D_{R,1}$ and $p=\Pr(Y=M)$. Only the state after $k-1$ selections and no rejections has threshold $M$. Indeed, having fewer selections at the same rejection count weakly lowers the threshold by interlacing, and the final comparison into the one-slot corner is strict: for $j\ge2$ the marginal at $R+j-1$ draws and $j$ slots is strictly less than the corresponding marginal with one fewer draw and slot. To see strictness along this diagonal, use the marginal recursion
$$
 d_{u,j}=d_{u-1,j-1}+
 [d_{u-1,j}+G(d_{u-1,j})]-[d_{u-1,j-1}+G(d_{u-1,j-1})].
$$
The function $b+G(b)$ increases strictly on nonnegative arguments because $Y$ has positive mass at zero. The preceding marginals are strictly ordered whenever the lower one is positive and the two are distinct. For the needed strict ordering at each time, start with $d_{1,1}>d_{1,2}=0$. If $d_{u-1,j-1}>d_{u-1,j}$ then the displayed recursion gives $d_{u,j}<d_{u-1,j-1}\le d_{u,j-1}$ by time interlacing. The new boundary $d_{u,u}>d_{u,u+1}=0$ follows from the positive minimal order statistic of $u$ body draws (and directly for $u=1$). This proves strictness inductively. With just one slot the thresholds strictly increase in time since $g_{t,1}\ge c$.

At that corner let $x,y$ be visiting and selection mass. The [atom mass and intercept identities](../../README.md) at the top give $xp-y=r[Np-B_N(p)]$. With $b=D_{R-1,1}$ one has $M-b=G(b)\ge c$. Since $G(b)-G(M)\ge p(M-b)$, its contribution to (1) gives
$$
 NS_{N-1}\ \ge\ Rr[Np-B_N(p)](M-b)>0 .
$$
The last strict inequality uses $N>k$ and $p>0$, so there is positive probability of more than $k$ successes.

## An announced mixture of the two horizons

Normalize the mean to one. Let $\rho(u)$ be the infimum of $[(1-u)D_{N,k}+uD_{N-1,k}]/[(1-u)P_N+uP_{N-1}]$ over common laws. The horizon is announced to the policy. Write $\delta=S_{N-1}(Y,c)$ and $P_*=P_N(Y,c)$. Then
$$
 \rho(u)=r+u\delta/P_*+O_{k,N}(u^2)\qquad (u\downarrow0).
$$

Here are details for transferring the fixed-law derivative through the infimum. For a mean-one law let $E=D_{N,k}-rP_N$. The [potential stability estimates](../stability.md) at horizon $N$ give $O(\sqrt E)$ error in every normalized Bellman coordinate, including the mean and the shorter root. Those estimates use online reward one. Changing back to mean one preserves the rate because online rewards are bounded between $k$ and $N$ and the normalized mean is a coordinate. The long prophet error is also $O(\sqrt E)$ by the definition of $E$.

For $N-1>k$ the short prophet divided by $N-1$ integrates the upper quantile integral $H$ against $\operatorname{Beta}(k,N-1-k)$. Up to the last interior optimizer knot $q_+<1$, its density divided by the long beta density is bounded. The stability proof gives a common upper envelope within $O(\sqrt E)$ of $H_*$ and a long-beta integral gap $O(E)$ below that envelope. Above $q_+$ the optimizer envelope is flat and $H(q_+)\ge H_*(q_+)-O(\sqrt E)$ by the interior knot estimate. Monotonicity gives the same lower bound throughout that final interval. This proves $O(\sqrt E)$ short prophet error. When $N-1=k$ both shorter rewards are identically $k$.

For each law the ratio has a uniform Taylor remainder $O(u^2)$ because all rewards are between $k$ and $N$. Its value at zero exceeds $r$ by $E/P_N$, and the slope there differs from $\delta/P_*$ by $O(\sqrt E)$ for small $E$. Laws with $E$ bounded away from zero cannot approach the infimum as $u\to0$. Completing the square in $E/N-O(u\sqrt E)$ gives the lower estimate. The long compact optimizer gives the upper estimate by simultaneous ordinary-law approximation at the two finite horizons. In particular introducing a sufficiently small positive probability of one fewer draw strictly raises the optimized mixed ratio. The value at $u=1$ is the shorter deterministic infimum, beyond the reach of this endpoint expansion.

The [Lean replay](lean/README.md) verifies a related Bernstein-polynomial endpoint extraction used in a thinning argument. The stationarity, flow identity (1), and comparison of deterministic infima have no end-to-end Lean proof here.

## What independent thinning proves

Let $L$ be an independent, announced positive-in-mean integer horizon with finite mean, and let $L_a\mid L\sim\operatorname{Bin}(L,a)$ for $0<a\le1$. Permit zero as a realized horizon and assign zero reward there. For any class of IID laws closed under independent replacement of observations by zero, write $v(L)$ for the infimum of $\mathbb E D_{L,k}/\mathbb E P_{L,k}$ over that class. Then $v(L)\le v(L_a)$.

Indeed, take any candidate law for $L_a$ and replace observations independently by zero with probability $1-a$ to construct a candidate for $L$. The offline reward is unchanged in expectation. Revealing all retention indicators before decisions can only improve the online value. Conditional on these indicators, the retained observations have the original IID law and the online optimum is exactly that for their known count. Taking the infimum proves the inequality.

At a compact optimizer for deterministic $N$ this argument yields $\sum_{t=0}^N\Pr(L_a=t) S_t\ge0$, with $L=N$ and $S_0=0$, by taking ordinary approximants jointly at finitely many horizons. Since $S_N=0$, division by $1-a$ followed by $a\uparrow1$ gives $NS_{N-1}\ge0$. This is the non-strict part of (1)'s consequence. The endpoint division and limit are the steps formalized above.

Thinning alone cannot establish the deterministic conjecture. Consider the class of all positive-retention thinnings of the three-point law with masses $(2/5,1/10,1/2)$ at $(0,5,9)$. The class is closed under further thinning. For $k=1$ its two-draw infimum is at most $35/36$, by the unthinned candidate. The [exact three-draw bounds](../../../coupling/README.md#optimizing-independent-thinning-over-every-keep-probability) give ratios strictly above $35/36$ throughout this class. The ratio extends continuously to retention zero with value one (the probability of two positive draws is of second order), so the strict gap is uniform by compactness. This is a violation for the restricted class only. It shows why the random-horizon comparison, even over a thinning-closed class of genuine laws, leaves a deterministic endpoint to control.
