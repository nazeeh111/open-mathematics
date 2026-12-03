# Uniform deletion above the positive-body layer

Fix capacity $k$. Write $N=n+1$, $R=N-k$, $m=R-1$, and $r=\mathrm{val}(k,N)$. Sample a word from any optimal longer full-coverage flow and delete one of its rejections uniformly. Let $A'(q)$ be the coverage of the projected flow. Let $p$ be the positive-body probability of the longer compact optimizer. Write $v_*=\lim_{n\to\infty}\mathrm{val}(k,n)$ and $F_*=k(1-v_*)$.

For every sufficiently large $n$ the projected flow satisfies
$$A'(q)\ge rB_{n,k}(q)\qquad(p\le q\le1).$$
The proof below also covers a strip of width $a_k n^{-3/2}$ below $p$. A lower interval of quantiles remains unresolved.

## The terminal-run margin

Write $T_t(q)=\Pr(\operatorname{Bin}(t,q)<k)$ and let $F,F'$ be the expected terminal selection runs in the longer and projected words. A forced selection has cutoff one. Every longer interior cutoff is at most $p$, by the [compact optimizer's binwise conditions](../beta-certificate.md). Its expected terminal run is $F=rN T_n(p)$ by stationarity. The zero-atom identity gives $rR T_N(p)=k(1-r)$, so $F\to F_*$. The [positive-frequency asymptotic](../positive-frequency.md) gives $p\sim\log n/n$.

Let $G$ be the run of selections immediately before the last rejection in the longer word and put $g=\mathbb E G$. Write $h$ for the probability that the final rejection is made while there are slots left. The terminal run is positive precisely on this event, so $F/k\le h\le F$. In the long column with one rejection remaining, write $x_s,t_s$ for the live visiting masses and cutoffs. Then $g=\sum_s x_s t_s$ and $h=\sum_s x_s(1-t_s)$. Thus
$$p h-(1-p)g=\sum_s x_s(p-t_s).$$
For all sufficiently large $n$, the right side is bounded below by $c_k/n$ for some $c_k>0$. Indeed, since $h\ge F/k$ and $F\to F_*>0$, one of the $k$ live states in this column has visiting mass bounded below by a positive constant. If its cutoff is below $p-1/(2N)$, the assertion follows directly. Otherwise the [stop-loss bound below](#interior-cutoffs-after-projection) gives $x_s\le C_k N(p-t_s)$, which gives the same assertion. It follows that $g\le pF/(1-p)-c_k/n$, after adjusting the constant. Only deletion of the final rejection changes the terminal run, in which case it adds $G$. Therefore
$$F'=F+\frac gR\le F+\frac{pF}{R(1-p)}-\frac{c_k}{nR}.$$

The short benchmark's allowable terminal mass at layer $q<1$ is
$$C(q)=\frac{k-rB_{n,k}(q)}{1-q}.$$
The identity $B_{n,k}(q)+(1-q)B'_{n,k}(q)=k+mT_n(q)$ follows by writing $B_{n,k}=k[1-T_n]+\mathbb E[\operatorname{Bin}(n,q)\mathbf 1_{\{\operatorname{Bin}(n,q)<k\}}]$ and using $B'_{n,k}=nT_{n-1}$. Thus the sign of $C'(q)$ is the sign of $k(1-r)-rmT_n(q)$, and the minimum occurs at $\bar q$ solving $mT_n(\bar q)=R T_N(p)$. This solution exists for large $n$ because $k(1-r)/r$ stays bounded and $m$ tends to infinity. At the longer zero-atom layer the tangent gives $k-F(1-p)=rB_{N,k}(p)$, and hence
$$C(p)-F=\frac{r p T_n(p)}{1-p}=\frac{Fp}{N(1-p)}.$$

Moving from $p$ to the minimizer changes this margin by a smaller order. Indeed $T_N(p)=T_n(p)[1-p\theta_n(p)]$, where $\theta_n$ is the last-term fraction of the lower tail. By the [tail asymptotics](../positive-frequency.md), $\theta_n(p)\to1$ and $p\sim\log n/n$. The log ratio $mT_n(p)/(RT_N(p))$ is positive and $O(p)$, so $\bar q>p$. The tail equation gives $n\bar q\sim\log n$, by the same inversion as for $p$. The logarithmic derivative of $T_n$ has magnitude asymptotic to $n$ throughout $[p,\bar q]$, giving $\bar q-p=O(p/n)$. There $T_n=O(1/n)$ and $T'_n=O(1)$, hence the formula for $C'$ implies $C''=O(n)$. Since $C'(\bar q)=0$, it follows that $C(p)-C(\bar q)=O(p^2/n)=o(n^{-2})$. The difference between $Fp/[N(1-p)]$ and $Fp/[R(1-p)]$ has absolute value $O_k(p/n^2)=o(n^{-2})$. Together with the bound on $F'$ this yields, for some $d_k>0$ and all sufficiently large $n$,
$$\min_{q<1} C(q)-F'\ge \frac{d_k}{n^2}.$$

## Interior cutoffs after projection

Use remaining-slot and remaining-rejection indices $(j,b)$ in the long rectangle. Put $x=x_{j,b}$ and $t=t_{j,b}$ for the visiting mass and cutoff of the long state with the same indices as a projected interior state. Put $x_+=x_{j,b+1}$ and $t_+=t_{j,b+1}$ for its other predecessor under deletion. Unvisited states can be given cutoff zero. The long rejection edge from $(j,b+1)$ enters $(j,b)$, so
$$x\ge (1-t_+)x_+\ge(1-p)x_+.$$

The contribution to the projected state's masses from a deletion in the past comes from $(j,b)$ and is proportional to $R-b$, the number of past rejections there. The contribution from deletion at a later position comes from $(j,b+1)$. If the current decision is selection, there are $b+1$ possible future deletions. If it is a kept rejection, there are $b$ possible future deletions. A deleted current decision contributes no visit at this position of the shortened word. At layer $p$, writing projected visiting and selection masses as $x',y'$ gives exactly
$$
R(y'-px')=(R-b)x(t-p)+x_+[(b+1)t_+-p(b+t_+)] .
$$
Here $1\le b\le R-1$. The first term is nonpositive, and the bracket is at most $p$. A positive bracket requires $t_+\ge p[1-1/(b+1)]$.

Use the normalized beta measure $\nu=\operatorname{Beta}(k,R)$. The [binwise convex-order comparison](../beta-certificate.md) bounds the stop-loss integrals of the positive-threshold cutoffs by those of $\nu$ on $(0,p)$. In particular, for $q\le p$,
$$
\sum_{\text{long interior }s} x_s(t_s-q)^+
 \ \le\ rN\int_q^p(u-q)\,d\nu(u).
$$
All interior states belong to positive bins, and the bin at zero reward begins at $p$ and is omitted from both sides. The density of $\nu$ is bounded by a constant depending only on $k$ on $[p-1/N,p]$ for large $n$. Indeed it is $(N-1)$ times the probability of $k-1$ hits in $\operatorname{Bin}(N-2,u)$. At $p$ this point probability is $O(1/n)$ by the tail estimate. Uniformly over this strip its ratio to the value at $p$ is bounded: $u/p=1+O(1/\log n)$ and $N|p-u|\le1$. Therefore the right side of the stop-loss comparison is $O_k(N(p-q)^2)$ in this strip. Two consequences are
$$
x_s=O_k(N(p-t_s))\quad\text{if }p-1/(2N)\le t_s\le p,
\qquad
\sum_{t_s\ge p-\delta}x_s=O_k(N\delta)\quad(0<\delta\le1/(2N)).
$$
For the first use $q=2t_s-p$ and divide by $p-t_s$ if it is positive. If $t_s=p$, use $q=p-\delta$ and let $\delta\downarrow0$ to get zero mass. For the second use $q=p-2\delta$, so every displayed cutoff contributes at least $\delta$ times its mass.

For $b\le\sqrt R$, a positive merged deficit requires $x>0$ and $(R-b)x(p-t)< p x_+$. As $x_+\le x/(1-p)$, this implies $p-t=O(p/R)$, and hence $x=O_k(p)$. Summing the upper bounds $p x_+/R$ over at most $k\sqrt R$ such states gives $O_k(p^2/\sqrt R)$. For $b>\sqrt R$, a positive deficit requires $t_+\ge p-p/\sqrt R$. The total $x_+$ of these states is $O_k(Np/\sqrt R)$ by the second stop-loss consequence, giving again $O_k(p^2/\sqrt R)$ after multiplying by $p/R$. Thus the whole excess at $p$ is
$$
\sum_{\text{projected interior}}(y'-px')^+
=O_k(p^2/\sqrt R)=o(n^{-2}).
$$

Finally $A'(q)=k-F'(1-q)-\sum_{\text{projected interior}}(y'-qx')^+$. The last sum decreases with $q$, and it vanishes for $q\ge2p$, since every future-deletion cutoff is at most $(b+1)p/(b+p)\le 2p/(1+p)$ and the past-deletion cutoffs are at most $p$. On $[p,2p]$ the forced-line margin is $(1-q)(C(q)-F')\ge (1-2p)d_k/n^2$, which absorbs the excess. Above $2p$ the forced-line bound suffices, including at $q=1$ by continuity.

## A strip below the positive-frequency layer

There exists $a_k>0$ such that the projected guarantee also holds on $p-a_k n^{-3/2}\le q\le p$ for all sufficiently large $n$. Put $q=p-d$, initially with $0\le d\le n^{-3/2}$. We retain the notation of the merged-state formula above and use the bounds on the old cutoff distribution within $1/N$ of $p$.

For $b\le\sqrt R$, a positive merged excess implies
$$
 (R-b)x(p-t)< (R-b)xd + x_+(bd+p),
$$
because $b(t_+-q)+t_+(1-q)\le bd+p$. Since $x_+\le x/(1-p)$, this requires $p-t=O(d+p/n)$. The sum of $x$ in such cells is $O_k(Nd+p)$ by the old cutoff tail bound. Their contribution to the projected excess is at most the sum of $xd+x_+(bd+p)/R$, or $O_k((Nd+p)(d+p/n))$.

For $b>\sqrt R$, first bound the past-deletion contributions by the old stop-loss sum $\sum x(t-q)^+=O_k(Nd^2)$. For the future contributions use
$$
 [b(t_+-q)+t_+(1-q)]^+
 \le b(t_+-q)^+ + p\mathbf1_{\{t_+\ge q-p/\sqrt R\}} .
$$
Summing and dividing by $R$ gives $O_k(Nd^2+p(d+p/\sqrt R))$, since $d+p/\sqrt R=o(1/N)$. Summing the two column ranges yields
$$
 \sum_{\text{projected interior}}(y'-qx')^+
   =O_k(Nd^2+pd+p^2/\sqrt R).
$$
At $d\le a_k n^{-3/2}$ the last two terms are $o(n^{-2})$. Choose $a_k\le1$ sufficiently small that the first term, including its implied constant, is below $d_k/(4n^2)$. For all sufficiently large $n$ the terminal margin $(1-q)d_k/n^2$ then absorbs the entire excess.

Combining with the [small-quantile bound](deletion-window.md), any remaining failure of this specific projection, for fixed $k$ at sufficiently large horizons, must lie strictly between $[(1/r-1)/\binom n{k+1}]^{1/k}$ and $p-a_k n^{-3/2}$. The two bounds still leave an interval of quantiles.
