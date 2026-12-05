# Where the mean-height separator changes direction

Fix $k$ and let $N\to\infty$. Use any [compact optimizer](../compact.md) $(Y,c)$ at horizon $N$, normalized to $\mathbb E Y+c=1$. It represents a limit of ordinary IID laws with mean one. Both $Y$ and $c$ may depend on $N$. Put $p_N=\Pr(Y>0)$, $p=(\log N)/N$, and $S(y)=\Pr(Y>y)$. Then
$$
 \mathcal L\!\left(\left.\frac{\log Y}{\log N}\ \right|\ Y>0\right)
 \ \Longrightarrow\ \operatorname{Uniform}[1-k,1].
 \tag{1}
$$

Write $d_{t,j}=D_{t,j}-D_{t,j-1}$ for the compact Bellman price with $t$ future draws, and put $t_j=\min\{t\ge0:d_{t,j}\ge1\}$ on the finite rectangle. For all sufficiently large $N$ these crossings exist. Their locations are
$$
 t_1=1,\qquad t_j\sim j\,k^{1-1/j}(N/\log N)^{1-1/j}
 \qquad(2\le j\le k). \tag{2}
$$
The results hold along every choice of optimizers. For ordinary duals approaching the exact finite infimum, the [branch separator](../ordered-cuts/branch-separator.md) can be chosen with its turns on the scales (2). In particular the possible cancellations can all be confined to the last $O_k((N/\log N)^{1-1/k})$ draws for $k\ge2$.

## The conditional body law

We use three existing estimates with constants depending only on $k$. The [zero-atom equation](positive-frequency.md) gives $p_N\sim p$. In an optimal quantile flow the probability of reaching the forced boundary with all $k$ slots is at least $\eta_k>0$. Every interior price with $j$ slots and $b$ remaining rejections satisfies $d_{b+j-1,j}\ge c_k N(b/N)^k$. Both assertions follow from the [high-tier and survival bounds](terminal-survival.md).

The compact call is $G(d)=c+\mathbb E(Y-d)^+$. In row one the price increment is $G(d_{t,1})\le1$. For $j\ge2$, cancellation of the two escaped-mean terms gives
$$
 d_{t+1,j}-d_{t,j}=\int_{d_{t,j}}^{d_{t,j-1}} S(y)\,dy .
 \tag{3}
$$
The prices are nonnegative, increasing in $t$ and decreasing in $j$. From (3) and $S\le p_N$ it follows by induction with Pascal's identity that
$$
 d_{t,j}\le {t\choose j}p_N^{j-1} \qquad(j\ge1).
 \tag{4}
$$
The base row is $d_{t,1}\le t$; initially all prices vanish.

For $y>0$ let $M(y)$ be the total visiting mass at live states of price at most $y$, including forced states. [Stationarity](README.md#complementary-slackness-at-each-body-gap) gives
$$
 M(y)=r_N N\Pr(\operatorname{Bin}(N-1,S(y))<k),\qquad
 r_N=\operatorname{val}(k,N).
 \tag{5}
$$
This is the tangent-slope identity immediately above height $y$; since the body and price sets are finite it also holds when $y$ itself is an atom. Here $r_N$ is bounded away from zero.

Fix $1-k<\alpha<1$ and take any $y=N^{\alpha+o(1)}$. The high-tier bound and at most unit visiting mass per cell give
$$
 M(y)\le k+C_k N(y/N)^{1/k}.
$$
Conversely (4) shows that in the row with all $k$ slots every cell with $k\le t=b+k-1\le (y/p_N^{k-1})^{1/k}$ has price at most $y$. Each such cell has visiting mass at least $\eta_k$, since the event of reaching the forced boundary with all slots visits them all. The upper limit on $t$ tends to infinity and is $o(N)$ in the stated range. The two bounds give
$$
 M(y)=N^{(k-1+\alpha)/k+o(1)} .
$$
Uniformly for $0\le s\le p_N$, the logarithm of the binomial lower-tail probability in (5) is $-Ns+O_k(1+\log\log N)$. Indeed the zero-count term gives the lower bound, and factoring it out of the first $k$ binomial probabilities leaves a sum at most $C_k(1+(Ns)^{k-1})$; also $Np_N^2=o(1)$. Thus
$$
 S(y)/p\longrightarrow (1-\alpha)/k. \tag{6}
$$
Divide by $p_N/p\to1$ to obtain the conditional survival limit inside $[1-k,1]$. Monotonicity gives the limits at both endpoints and outside by squeezing. This proves (1).

## The Bellman prices at the separator

Fix a row $2\le j\le k$. Write $T=p^{-(j-1)/j}$ and $h_i=T^i p^{i-1}=p^{i/j-1}$ for $1\le i\le j$. For $x\ge0$,
$$
 \frac{d_{\lfloor xT\rfloor,i}}{h_i}\longrightarrow
 \frac{x^i}{i(kj)^{i-1}}. \tag{7}
$$
In row one, $G(d)=1-\int_0^d S(y)\,dy$. On $t\le CT$ the increments therefore equal $1+O_C(Tp_N)=1+o(1)$, proving (7) for $i=1$.

For $2\le i\le j$, (4) bounds $d_{t,i}$ by $O_C(h_i)$ on the same interval, and $h_i/h_{i-1}=Tp\to0$. By (6), for any fixed $0<\varepsilon<K$, uniformly on $\varepsilon h_{i-1}\le y\le K h_{i-1}$,
$$
 S(y)/p\longrightarrow (i-1)/(kj).
$$
Indeed both endpoints have exponent $1-(i-1)/j$ and the survival is monotone. The integral below $\varepsilon h_{i-1}$ contributes at most $\varepsilon h_{i-1}p_N$. Using (3), first taking $N\to\infty$ then $\varepsilon\downarrow0$, gives uniformly for $t\le CT$
$$
 \frac{T}{h_i}(d_{t+1,i}-d_{t,i})
  =\frac{i-1}{kj}\frac{d_{t,i-1}}{h_{i-1}}+o(1).
$$
Here $h_i=Tp h_{i-1}$. Starting with uniform convergence in row one and summing these increments as Riemann sums proves (7) uniformly on each bounded $x$-interval by induction. At $i=j$, $h_j=1$ and the polynomial on the right crosses one at $x=j k^{1-1/j}$. Monotonicity of the prices gives (2) by evaluating on both sides of that point. Row one hits one at its first step exactly.

The same argument determines prices throughout every sublinear polynomial time scale. For $T=N^{\beta+o(1)}$, $0<\beta<1$, and $1\le i\le k$,
$$
 d_{\lfloor T\rfloor,i}\sim
 \frac{1}{i}\left(\frac{1-\beta}{k}\right)^{i-1}T^i p^{i-1}.
$$
Indeed now $h_{i-1}=T^{i-1}p^{i-2}$ has exponent $1-(i-1)(1-\beta)$ strictly between $1-k$ and $1$ for $i\ge2$. Thus (6) supplies the drift coefficient $(i-1)(1-\beta)/k$ in place of $(i-1)/(kj)$. As $Tp\to0$, all error bounds and the Riemann-sum induction still apply.

In the row of the mean-height comparator with $j$ slots, a price is at least one precisely for $b+j-1\ge t_j$, where $b$ counts remaining rejections. Reading the word forward, the selection in that row therefore occurs with $t_j+O_k(1)$ draws remaining: more explicitly, the number of preceding rejections is $N-k-\max(0,\min(N-k,t_j-j))$, by counting the eligible columns $1\le b\le N-k$. The number of preceding selections is $k-j$. Thus the selection has exactly $t_j$ draws remaining including the current one whenever $j\le t_j\le N-k+j$. This also proves the terminal-window claim because the common cells must have a positive prefix selection count.

For each fixed $N$, the compact optimizer is approached by [ordinary rare-spike laws](../compact.md) of mean exactly one, with all the finitely many Bellman values converging. At integer times bracketing $(j k^{1-1/j}\pm\delta)T$ the two inequalities against one are strict for all large $N$ and fixed sufficiently small $\delta>0$. They persist for all sufficiently close approximants, simultaneously for all rows. Taking $\delta$ to zero along a sufficiently slow sequence proves the claimed existence of ordinary duals with relative crossing errors tending to zero and ratios arbitrarily close to the respective finite values. No assumption about equality of the entire separator word at a price tie is needed. These estimates locate the coupling between the branches; determining its effect on the sign of the adjacent value difference is still open.
