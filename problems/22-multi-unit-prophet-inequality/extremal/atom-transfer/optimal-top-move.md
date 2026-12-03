# Optimal size of the highest-atom correction

Fix capacity $k$ and put $N=n+1$. In the compact optimizer at $n$ draws let $m$ be the mass at the largest body reward $M$, $c$ the escaped mean, and $x$ the visiting mass at the unique top-threshold cell. Write $r=\operatorname{val}(k,n)$. Within the [highest-atom move family](README.md), for all sufficiently large $n$ the best reduction of the longer trial slack $D_N-rP_N$ equals
$$
 c x m\left(\frac{k}{k+1}+O_k(n^{-1})\right).
$$
The move uses the full permitted height $c$ and a unique moved mass $e_*$, with $1-e_*/m=\Theta_k(n^{-1})$. In particular it leaves a positive fraction of order $1/n$ of the original top atom at its old location. This optimizes the trial slack, which is the quantity whose nonpositive sign suffices for the adjacent comparison.

**Online response.** Let $v=he$ be the moved mean ($0\le e\le m$, $0<h\le c$). By the [early threshold separation](../top-frequency.md), the integration intervals at rows $j\ge2$ in the exact response recursion lie below $M$ for large $n$. In fact they lie within two units above the old initial threshold $y_j$, since the new unperturbed price rises by at most one and the propagated price shift is at most $v\le1$. Consequently the integrand there is the old survival function $S$. The online reduction $U(v)$ starts at row one with $u_1=v$ and composes the nondecreasing concave maps $u\mapsto\int_{\theta_j}^{\theta_j+u}S(z)\,dz$ at the other rows. It depends only on $v$.

Let $t_j$ be the old cutoff at the initial corner with $j$ slots. On $[y_j,y_j+2]$, $S$ is at most $t_j$ and at least $t_j-O_k(n^{-2})$, including the right limit at $y_j$. Indeed these heights are macroscopic; by the [upper-band estimates](../upper-band.md) only boundedly many atoms meet the interval and each has mass $O_k(n^{-2})$. Also $t_j\ge c_k/n$ for $j\ge2$. Since $x=\prod_{j=2}^k t_j$, every secant slope of $U$ on $[0,cm]$ lies between $x(1-C_k/n)$ and $x$. This also covers $k=1$ with $U(v)=v$.

**Optimizing the move.** Its prophet cost is $hL_N(e)$, with $L_N(e)=\mathbb E(\operatorname{Bin}(N,e)-k)^+$. This function vanishes at zero and is strictly convex for $0<e<1$. At fixed positive $v$, the cost $h L_N(v/h)$ strictly decreases with $h$, so the best height is $c$. The remaining objective $U(ce)-rcL_N(e)$ is strictly concave. Its benefit has a positive initial slope and $L_N'(0)=0$.

Top-bin stationarity gives $x=rn\Pr(\operatorname{Bin}(n-1,m)\ge k)$, and $m=\Theta_k(n^{-2})$. The cost derivative is $L_N'(e)=N\Pr(\operatorname{Bin}(n,e)\ge k)$. For $0\le\alpha\le1$, the exact-$k$ term dominates these tails with relative error $O_k(nm)$ (interpret ratios at zero by continuity). It follows uniformly that
$$
 rL'_N(\alpha m)=x\alpha^k(1+O_k(1/n)).
$$
At the upper endpoint there is a more precise identity:
$$
 \frac{rL'_N(m)}x
 =\frac{N}{n}\left(1+
 \frac{m\Pr(\operatorname{Bin}(n-1,m)=k-1)}
      {\Pr(\operatorname{Bin}(n-1,m)\ge k)}\right)
 =1+\frac{k+1}n+O_k(n^{-2}).
$$
For the second equality, divide the numerator by the exact-$k$ point probability to obtain $k(1-m)/(n-k)$, then use the relative tail estimate. At $e=m(1-b/n)$ for fixed $b>0$, the same derivative ratio is $1+(k+1-kb)/n+O_{k,b}(n^{-2})$. Indeed the logarithmic derivative of the binomial tail with respect to $\log e$ is $k\Pr(\operatorname{Bin}(n,e)=k)/\Pr(\operatorname{Bin}(n,e)\ge k)=k+O_k(1/n)$ throughout that interval.

Taking any fixed $0<b<(k+1)/k$ makes the cost slope exceed the upper benefit slope there. Taking a sufficiently large fixed $b$ makes it less than the lower benefit slope. This brackets the unique maximizer and yields $\liminf n(1-e_*/m)\ge(k+1)/k$. Finally, integrating the uniform derivative estimate shows that at $e=\alpha m$ the reduction divided by $cxm$ is $\alpha-\alpha^{k+1}/(k+1)+O_k(n^{-1})$. The claimed maximum follows. Thus a sufficient condition for eventual strict decrease is $\limsup (D_N-rP_N)/(cxm)<k/(k+1)$, with all four rewards and parameters evaluated on the respective short optimizers as above. An upper bound of this strength for the residual slack remains unproved.

At one selection $U(v)=v$ exactly, so the maximizing $e_*$ solves $1-(1-e_*)^n=1/[r(n+1)]$, while $1-(1-m)^{n-1}=1/(rn)$. The same derivative expansion with no online slope error gives $n(1-e_*/m)\to2$. Run `python3 optimal-top-check.py` for exact enclosures, printed as the horizon followed by outward integer bounds on $10^4 n(1-e_*/m)$.
