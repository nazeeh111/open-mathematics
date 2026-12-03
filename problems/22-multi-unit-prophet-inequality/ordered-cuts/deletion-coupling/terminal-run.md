# The forced end of an optimal word at adjacent horizons

Fix $k$ and let $F_n$ be the expected length of the terminal run of selections in a full-coverage optimal word flow forced to use all $k$ slots. This number is the same for all such flows. Writing $v_*=\lim_n\operatorname{val}(k,n)$, we have
$$
 F_n-F_{n+1}\sim k(1-v_*)\frac{\log n}{n^2}.
$$
In particular $F_n>F_{n+1}$ eventually. Deleting one rejection cannot shorten the terminal selection run of an individual word. Thus the endpoint means have the required order, with an explicit leading difference, for any proposed coupling of an optimal long flow to an optimal short flow. The interior edge conditions of the [deletion criterion](README.md) impose additional restrictions.

**Proof.** Write $r_n=\operatorname{val}(k,n)$, $a_n=1/r_n-1$, and $p_n$ for the probability of a positive observation in the normalized compact optimizer's body. Put $x_n=np_n$, $H_n(p)=\Pr(\operatorname{Bin}(n,p)<k)$ and $\theta_n(p)=\Pr(\operatorname{Bin}(n,p)=k-1)/H_n(p)$. Forced visits are precisely the terminal selections following the last rejection. The [stationarity identities](../../extremal/README.md) give $F_n=nr_n H_{n-1}(p_n)$ and $(n-k)H_n(p_n)=ka_n$. Since $H_n=H_{n-1}(1-p\theta_{n-1})$,
$$
 F_n=k(1-r_n)\frac{n}{n-k}\frac1{1-p_n\theta_{n-1}(p_n)}. \tag{1}
$$

For comparison let $s_n$ solve $(n+1-k)H_{n+1}(s_n)=ka_n$. The [tail inversion proof](../../extremal/positive-frequency.md) gives $x_n\sim\log n$ and $n^2(p_n-s_n)=x_n-1+o(1)$. Now the [two-sided adjacent bound](../../thinning-variation/README.md) gives $|\log a_{n+1}-\log a_n|=O_k(n^{-2})$ since $r_n$ stays away from zero and one. This logarithmic difference equals that between $H_{n+1}(p_{n+1})$ and $H_{n+1}(s_n)$. Both intensities are asymptotic to $\log n$, and on the interval between them the absolute logarithmic derivative of $H_{n+1}$ is $(n-k+2)\theta_{n+1}(p)/(1-p)\sim n$. Consequently $p_{n+1}-s_n=O_k(n^{-3})$ in both directions. This sharpens the one-sided frequency statement to
$$
 n^2(p_n-p_{n+1})=x_n-1+o(1),\qquad
 n(x_{n+1}-x_n)\longrightarrow1 .
$$
The second identity follows by substituting the first into $n(x_{n+1}-x_n)=x_n-n(n+1)(p_n-p_{n+1})$.

Set $z_n=\theta_{n-1}(p_n)$. The reciprocal $1/z_n$ is a smooth rational function of $(1/x_n,1/n)$ near $(0,0)$ with value one at the origin. Indeed its $j$th term, the ratio of the mass at $k-1-j$ to that at $k-1$, is
$$
 \frac{(k-1)(k-2)\cdots(k-j)}
 {\prod_{h=0}^{j-1}(1+(1-k+h)/n)}
 (1/x_n-1/n)^j,\qquad 0\le j<k.
$$
Thus $z_n\to1$ and $z_{n+1}-z_n=O_k(n^{-2}+1/(nx_n^2))$. It follows that $p_nz_n-p_{n+1}z_{n+1}\sim\log n/n^2$: the term from changing $z_n$ is $o(\log n/n^2)$. In (1) both of the first two variable factors have adjacent differences $O_k(n^{-2})$. The reciprocal final factor tends to one and its adjacent difference is asymptotic to $\log n/n^2$. This gives the claimed coefficient.

## How often the deleted rejection must be the last

Let $N=n+1$, $R=N-k$, and let $G$ be the number of selections strictly between the last two rejections of a long word ($R\ge2$). Exactly these selections are added to its terminal run if the last rejection is deleted. All other deletions preserve the terminal run length. This statement holds also for adjacent rejections, when $G=0$. In any deletion coupling of optimal flows,
$$
 F_n-F_N=\mathbb E[G\,\mathbf1_{\{\text{last rejection deleted}\}}].
$$
Moreover $\mathbb EG\le p_N/(1-p_N)$. Indeed the run is exactly the selections in the column with one rejection remaining. The expected number of live visits there is at most $1+\mathbb EG$: at most one visit ends in a rejection, and all other visits end in one of those selections. Every live cutoff there is at most $p_N$ because its compact Bellman threshold is strictly positive and the optimal flow rejects body zeros. The same bound on $\mathbb EG$ therefore holds for any representation of those edge masses by words.

When a coupling exists, $\mathbb EG>0$ eventually by the strict difference in $F$. Under the probability law that weights each word and deletion by $G/\mathbb EG$, the probability of deleting the last rejection is at least
$$
 \frac{(F_n-F_N)(1-p_N)}{p_N}
  =\frac{k(1-v_*)+o(1)}{n}.
$$
If the deletion rank is chosen uniformly conditional on each word, this probability would be exactly $1/R$. Therefore uniform deletion cannot map an optimal longer flow to an optimal shorter flow for all sufficiently large $n$ whenever $k(1-v_*)>1$. The [finite deficit lower bound](../../near-capacity/growing-rejections.md) gives $k(1-v_*)\ge c\sqrt k$, so the obstruction applies to every sufficiently large fixed $k$. It concerns exact optimality of the projected flow. The monotonicity conjecture only requires its guarantee to reach $v_N$, a weaker target when $v_n>v_N$.
