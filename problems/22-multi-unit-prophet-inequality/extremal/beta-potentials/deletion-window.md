# Which quantiles still need checking after deleting a rejection?

Let $N=n+1$, $1\le k<n$, and $R=N-k$. Sample a decision word from a longer optimal full-coverage flow and delete a uniformly chosen rejection. Write $r=\operatorname{val}(k,N)$ and let $p$ be the probability of a strictly positive draw in the longer [compact optimizing body](../uniqueness.md). For the projected flow write $A'(q)$ for expected coverage of the top $q$ fraction of draws under its quantile policy.

It suffices to prove $A'(q)\ge rB_{n,k}(q)$ in the **open interval** $(q_-,q_+)$, where
$$
 q_-=\left(\frac{1/r-1}{\binom n{k+1}}\right)^{1/k},
 \qquad
 q_+=\max\left\{\frac{2p}{1+p},\ 1-\frac{k(1-r)}{F+k/R}\right\},
 \qquad
 F=rN\Pr(\operatorname{Bin}(n,p)<k).
$$
In fact the coverage inequality already holds at every $q\in[0,1]$ outside this interval. For fixed $k$ and increasing $n$, $q_-$ has order $n^{-1-1/k}$ and $q_+=(2+o(1))\log(n)/n$. For two choices at longer horizons 8, 9, 10 and 11 the projected coverage does fail inside this interval for every optimal longer flow. [Exact obstruction](../../ordered-cuts/deletion-coupling/uniform/README.md)

## A bound that holds before optimizing

For *any* distribution of decision words with exactly $k$ selections, let $A_N(q)=\sum_s\min(qx_s,y_s)$ be its full quantile coverage, using the cell visiting and selecting masses. After deleting one rejection uniformly, use the resulting word distribution to compute new cell masses and the associated coverage $A'$. Then
$$
 R A'(q)\ge(R-1)A_N(q)+kq .
$$
Indeed, at a visited interior cell write $t=y_s/x_s$ and $b$ for the remaining number of rejections. In units of $x_s/R$, deleting a past rejection contributes $(R-b)\min(q,t)$ to the sum of minima before merging new cells. Deleting a future rejection contributes $\min(q(b-1+t),bt)$: a selection permits $b$ future choices, and a rejection only $b-1$. Since
$$
 \min(q(b-1+t),bt)\ge (b-1)\min(q,t)+qt,
$$
the two contributions together give at least $(R-1)\min(q,t)+qt$. The forced boundary has only earlier deletions and contributes $Rq$ in these units; exhausted visits contribute zero selection mass. Merging contributions can only increase the minimum of the two sums. Summing over cells uses $\sum_s y_s=k$ and proves the bound.

Now take an optimal longer flow, giving $A_N\ge rB_{N,k}$. Let $X\sim\operatorname{Bin}(n,q)$ and $Y\sim\operatorname{Bin}(N,q)$. The benchmark increment is $q\Pr(X<k)$. Also $Nq\Pr(X\ge k)=\mathbb E[Y\mathbf1_{Y\ge k+1}]$, by singling out one trial. These two identities give
$$
 R(A'(q)-rB_{n,k}(q))
 \ge k\{q(1-r)-r(1-q)\Pr(X\ge k+1)\}.
$$
For example, to check the algebra use $Rq\Pr(X\ge k)-\mathbb E(Y-k)^+=k(1-q)\Pr(X\ge k+1)$. The union bound $\Pr(X\ge k+1)\le\binom n{k+1}q^{k+1}$ proves the low-quantile claim.

## The upper end of the interval

At the longer optimum all interior thresholds are positive and the associated quantile policy is Bellman-optimal on its compact body. Thus an interior acceptance probability is at most $p$ because a zero draw has to be rejected. In a projected interior cell, the contribution from a past deletion retains its old cutoff, and that from a future deletion has cutoff $bt/(b-1+t)$. For this latter contribution $b\ge2$ because $b=1$ would reach a new forced cell. The cutoff is at most $2p/(1+p)$. These contributions merge by averaging cutoffs with their visiting masses as weights. Original forced visits remain forced. Therefore every projected interior cutoff is at most $2p/(1+p)$.

Write $F'$ for the expected number of forced selections at the shorter horizon. In a word these are exactly the consecutive terminal selections. Removing a rejection changes their number only if it is the last rejection. That occurs with probability $1/R$ and can add at most $k$ selections. Hence $F'\le F+k/R$, where the formula for the longer forced mass $F$ comes from the [threshold-zero visitation identity](../README.md#the-order-statistic-measures-at-a-compact-optimum). Above all interior cutoffs the coverage equals $k-F'(1-q)$. For $q\ge q_+$ this is at least $rk\ge rB_{n,k}(q)$.

Finally the [zero-atom identity](../README.md#zero-mass-is-determined-by-the-value) yields
$$
 k(1-r)=rR\Pr(Y_p<k)\ge rR(1-p)\Pr(X_p<k),
$$
where $Y_p$ and $X_p$ have the above binomial laws at $q=p$. It follows that
$$
 (F+k/R)/[k(1-r)]\le N/[R(1-p)] + 1/[R(1-r)] .
$$
For fixed $k$, $1-r$ is bounded away from zero and $p\sim\log(n)/n$ by the [positive-frequency estimate](../positive-frequency.md). Thus the second term in the maximum defining $q_+$ is at most $p+O_k(1/n)$, eventually smaller than $2p/(1+p)$. This also gives the stated order for $q_-$ using the uniform positive lower bound on $r$.
