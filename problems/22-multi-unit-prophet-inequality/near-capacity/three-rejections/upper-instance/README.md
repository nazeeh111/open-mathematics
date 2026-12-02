# A bounded top-three additive gap above 0.222

For every integer horizon $N\ge10{,}000$, take iid observations $Y$ in $[0,1]$ as follows. The probability at each listed reward is its intensity divided by $N$. The remaining probability is at zero.

| Reward | Intensity |
| ---: | ---: |
| $321/1000$ | $2503/1000$ |
| $475/1000$ | $1938/1000$ |
| $582/1000$ | $1015/1000$ |
| $1$ | $1696/1000$ |

The expected sum of the top three draws exceeds the optimal expected reward with up to three online selections by strictly more than $111/500$. This gives the upper certificate $\mathrm{val}(N-3,N)<1-(111/500)/N$: use $X=1-Y$. If the policy rejects the set $J$ of exactly three indices, its accepted $X$ sum is $\sum_{i=1}^N X_i-3+\sum_{i\in J}Y_i$. The first two terms are independent of the rejection decisions. An optimal policy for nonnegative $Y$ may fill its quota. Thus the additive prophet advantage is unchanged by the complement. The $X$ prophet reward is at most $N$.

## A uniform online bound by common refinement

Write the rewards and intensities as $(a_i,\lambda_i)$, with $\Lambda=\sum_i\lambda_i$ and $W=\sum_i\lambda_i a_i$. With state vector $v=(v_0,v_1,v_2,v_3)$, $v_0=0$, put
$$
F_0(v)=0,\qquad F_j(v)=\sum_i\lambda_i(a_i-v_j+v_{j-1})^+,\qquad T_h(v)=v+hF(v).
$$
At horizon $N$ the Bellman update is $T_{1/N}$ along the orbit from zero, since each finite reward $a_i$ has probability $\lambda_i/N$ and zero is rejected unless there is a tie. For $h\Lambda\le1$, $T_h$ is order-preserving and nonexpansive in the supremum norm: each positive-slot output is a convex combination of $v_j$ and the values $\max(v_j,a_i+v_{j-1})$, which individually have those properties.

On any uniform orbit from zero with $h\Lambda\le1$, the slot marginals $d_j=v_j-v_{j-1}$ stay nonnegative and weakly decrease in $j$. They increase weakly over time. To see this, put $C(x)=\sum_i\lambda_i(a_i-x)^+$, so $F_j=C(d_j)$ for $j>0$. Ordered margins give ordered drifts $F_0\le F_1\le F_2\le F_3$, and therefore $d_j^+=d_j+h(F_j-F_{j-1})\ge d_j$. For $j\ge1$, the Lipschitz bound on $C$ gives
$$
d_{j+1}^+ = d_{j+1}+h[C(d_{j+1})-C(d_j)]\le d_j.
$$
This propagates the order by induction. In particular $F_j$ decreases weakly over time and is between zero and $W$.

Let $V_L$ be the vector after $L$ steps of size $1/L$ from zero. Compare the $N$-step orbit with the common $NM$-step refinement, where $M=16{,}384$. At the start of a fine block of $M$ steps, put $h=1/N$ and write $v_\ell$ for the within-block state at step $\ell$. The difference between a single step $T_h(v_0)$ and the fine block endpoint is
$$
T_h(v_0)-v_M=\frac hM\sum_{\ell=0}^{M-1}\bigl[F(v_0)-F(v_\ell)\bigr].
$$
This difference is coordinatewise nonnegative. Each coordinate $j$ is at most $h[F_j(v_0)-F_j(v_M)]$ by the time monotonicity of $F$. Monotonicity of $T_h$ propagates the order between the coarse and fine states, and nonexpansiveness bounds the final norm gap by the sum of block norm gaps. Bound each block norm gap by the sum of its three coordinate bounds. The differences in $F_j$ telescope across blocks, and each begins at $W$ and ends nonnegative. Hence
$$
0\le V_N-V_{NM},\qquad \|V_N-V_{NM}\|_\infty\le\frac{3W}{N}.
$$
Grouping the same refinement into $M$ blocks of $N$ steps gives $V_{NM}\le V_M$. The online value at horizon $N$ is therefore at most the third positive-slot coordinate of $V_M$ plus $3W/N$.

## A Poisson lower bound for the finite prophet

At a layer with total intensity $\lambda$, the finite prophet count is $\min(3,\operatorname{Bin}(N,\lambda/N))$. A Bernoulli variable of mean $\lambda/N$ has at least as large an expectation under a concave function on the nonnegative integers as a Poisson variable of the same mean. In fact, the affine extrapolation from the concave function's values at zero and one dominates its values at every nonnegative integer, and the Bernoulli is supported on those two points. Apply this comparison coordinate by coordinate to the concave capped count of the sum. The finite count expectation is at least
$$
\mathbb E\min(3,\operatorname{Pois}(\lambda))
=3-e^{-\lambda}(3+2\lambda+\lambda^2/2).
$$
Multiplying these bounds by the respective reward gaps and summing gives a lower bound on the finite prophet for every $N$.

## Exact replay

Run `python3 verify.py` in this directory. The verifier rounds each coarse Bellman update upward to the fixed rational grid of step $10^{-12}$. Monotonicity ensures that the computed vector bounds the exact orbit. It bounds $e^{-\lambda}$ above by the reciprocal of the degree-40 positive Taylor sum for $e^\lambda$. The strict final inequality compares the resulting prophet lower bound against the rounded online upper bound plus $3W/10{,}000$. It uses only integer and rational arithmetic.

The same replay also proves a gap above $1/5$ for every $N\ge23$. It evaluates the finite binomial prophet exactly and the rounded Bellman recursion for $23\le N<600$. For $N\ge600$ it uses the common-refinement error $3W/600$. For a specific smaller horizon with $N\ge8$, the function `finite_ratio_upper(N)` computes the rational upper certificate directly, using the exact complement prophet denominator $N-W-3+P_{N,3}(Y)$.
