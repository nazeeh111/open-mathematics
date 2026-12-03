# How the positive body frequency moves with the horizon

Fix $k$ and write $v_n=\mathrm{val}(k,n)$, $a_n=1/v_n-1$, $m=n-k$. Let $p_n$ be the probability of a positive draw in any compact optimizer's body, uniquely determined by the [stationarity theorem](README.md#zero-mass-is-determined-by-the-value). Set $x_n=np_n$ and $H_n(p)=\Pr(\operatorname{Bin}(n,p)<k)$. Then $mH_n(p_n)=ka_n$.

**Exact threshold for the adjacent sign.** For all sufficiently large $n$, let $s_n$ be the unique solution of $(m+1)H_{n+1}(s_n)=mH_n(p_n)$ (indeed this exists for every $n>k$). The desired comparison holds precisely when $p_{n+1}\le s_n$. Writing $a_*=\lim a_n$, one has
$$x_n=\log n+(k-1)\log\log n-\log\bigl(k(k-1)!a_*\bigr)+o(1),$$
$$n^2(p_n-s_n)=x_n-1+o(1),\qquad (p_{n+1}-s_n)_+=O_k(n^{-3}).$$
In particular $p_{n+1}<p_n$ at every sufficiently large horizon, and $\limsup_n n(x_{n+1}-x_n)=1$. Strict decrease of the positive frequency alone leaves a window between $s_n$ and $p_n$ in which the worst-case ratio can still increase.

**Nondegeneracy of the limiting ratio.** The [one-sided adjacent estimate](../thinning.md) gives convergence of $v_n$ and $(v_{n+1}-v_n)_+\le(k+1)/(2(n+1)^2)$. Uniformly, $v_n\ge1/(2k)$ by the one-choice half guarantee and the bound on the top-$k$ sum by $k$ times the maximum. For the half guarantee take the first value above half the expected maximum. At threshold $b$ the expected reward is at least $b\Pr(\text{hit})+\Pr(\text{no hit})\,n\mathbb E(X-b)^+$, and $n\mathbb E(X-b)^+\ge\mathbb E\max X_i-b$.

To bound $v_n$ away from one, for $n\ge4k$ take mass $1/n$ each at one and two and the rest at zero. With probability at least $4^{-k}/(16k!)$ the first $\lfloor n/2\rfloor$ draws have exactly $k$ ones and the rest zero. This follows from the binomial coefficient bound using $\lfloor n/2\rfloor-k+1\ge n/4$ and $(1-2/n)^n\ge1/16$ for $n\ge4$ (monotonicity follows from $\log(1+y)\le y$). The second half independently has at least this probability each of being all zero or containing exactly $k$ twos and all other values zero. Conditional on the first event and $j$ accepted ones, those continuations entail regret at least $k-j$ and $j$ respectively. The prophet is at most $2k$, giving a positive gap from ratio one depending only on $k$. Thus $0<a_*<\infty$.

**Inverting the tail.** Since $H_n(p_n)\sim ka_*/n$, $p_n\to0$: for $p\ge d>0$ the tail is exponentially small times a fixed polynomial in $n$. Also $x_n\to\infty$, since otherwise the zero-count probability stays bounded below on a subsequence. For $p_n\le1/2$ the binomial expansion gives $H_n(p_n)\le C_k e^{-x_n}(1+x_n^{k-1})$, so $x_n=O_k(\log n)$. Factoring out the largest term (index $k-1$) now gives
$$H_n(p_n)=\frac{e^{-x_n}x_n^{k-1}}{(k-1)!}\bigl(1+O_k(1/x_n+x_n^2/n)\bigr).$$
Indeed $(1-p_n)^n=e^{-x_n}(1+O(x_n^2/n))$, and each previous term has ratio $O_k(1/x_n)$ to its successor. Taking logs first gives $x_n/\log n\to1$ and then the stated expansion. The same estimates apply to $s_n$ at horizon $n+1$.

**One-step calculation.** Set $\theta_t(p)=\Pr(\operatorname{Bin}(t,p)=k-1)/H_t(p)$. Adding a trial gives $H_{n+1}(p)=H_n(p)(1-p\theta_n(p))$, and differentiation gives $-(\log H_t)'=(t-k+1)\theta_t/(1-p)$. Since $p_n\theta_n(p_n)\sim x_n/n$, which exceeds $1/m$ eventually, one has $s_n<p_n$. The mean-value theorem then yields for some $s_n<\xi<p_n$:
$$p_n-s_n=\frac{-\log(1-p_n\theta_n(p_n))-\log(1+1/m)}
{(n-k+2)\theta_{n+1}(\xi)/(1-\xi)}.$$
Both endpoint intensities are asymptotic to $\log n$, so the denominator is asymptotic to $n$ and $p_n-s_n=O(p_n/n)$. Hence $(n+1)\xi=x_n+O(p_n)$. By taking the ratio of the two highest binomial terms, both $\theta_n(p_n)$ and $\theta_{n+1}(\xi)$ are $1-(k-1)/x_n+O_k(x_n^{-2}+1/n)$ (they equal one for $k=1$). Expanding the two logarithms gives $n^2(p_n-s_n)=x_n-1+o(1)$; the possible error from the squared logarithm argument is $O_k(x_n^2/n)$ after scaling.

If $p_{n+1}>s_n$, then $v_{n+1}>v_n$. The one-sided bound and nondegeneracy imply $0<\log(a_n/a_{n+1})=O_k(n^{-2})$. This is exactly the log tail difference at $s_n,p_{n+1}$. Throughout that interval the negative logarithmic derivative is asymptotic to $n$, proving the claimed $O_k(n^{-3})$ bound. Combining the estimates shows $p_{n+1}<p_n$ eventually and $\limsup n(x_{n+1}-x_n)\le1$. A smaller limit superior would force $x_n/\log n$ below one by summing the increments. This proves equality.
