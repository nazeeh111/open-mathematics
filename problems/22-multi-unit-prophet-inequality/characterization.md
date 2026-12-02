# The finite-horizon game

Fix integers $n\ge k\ge1$. Each draw has a known nonnegative law with finite positive mean. The numerator optimizes over adapted policies with at most $k$ irrevocable selections, and the denominator is the expected sum of the $k$ largest observations. Expectations are taken before forming their ratio.

Write a draw as $f(U)$ with $U$ uniform on $(0,1)$ and $f$ a nonincreasing upper quantile function. Given the observed value, sampling uniformly in its quantile atom implements this representation. Such randomization cannot improve the optimal expected value, by conditioning on the policy's independent random seeds.

Let $x_{ij}$ be the probability of having $j$ slots immediately before draw $i$, and $y_{ij}$ the probability of having $j$ slots and accepting. Include the absorbing state $j=0$. The flow polytope has initial mass $x_{1k}=1$, all other initial masses zero, $0\le y_{ij}\le x_{ij}$, $y_{i0}=y_{i,k+1}=0$, and
$$x_{i+1,j}=x_{ij}-y_{ij}+y_{i,j+1}.$$
Set
$$A(q)=\sum_{i=1}^n\sum_{j=1}^k\min(y_{ij},qx_{ij}),\qquad
 B(q)=\sum_{h=0}^n\min(h,k){n\choose h}q^h(1-q)^{n-h}.$$
Then the exact value is
$$\max_{(x,y)}\inf_{0<q\le1} A(q)/B(q).$$
This is the DP/Prophet program of [Jiang, Ma and Zhang, §4.3](https://arxiv.org/html/2205.00588v5). Each minimum can be linearized by hypograph inequalities at its own $q$.

**Derivation.** For any admissible history-dependent policy the expected number of selected quantiles in $(0,q]$ is at most $A(q)$: each state's contribution is bounded by both acceptance mass and eligible mass, using independence of the fresh draw. Conversely, in each positive-mass state the rule $U\le y_{ij}/x_{ij}$ realizes both the prescribed flows and that upper envelope simultaneously for all $q$. The prophet collects exactly the capped eligible count on each layer. Integrating the layer inequality over nonnegative reward heights gives the universal lower guarantee, including unbounded integrable laws by Tonelli.

For the reverse direction let $c$ exceed the displayed program value. Compactness of the flow polytope and the finite intersection property supply finitely many $q_s>0$ for which no flow has all $A(q_s)\ge c B(q_s)$. The minimum of these finitely many slacks has strictly negative maximum by continuity. Finite-simplex minimax (continuous concave in the flows, linear in the simplex weights) gives probabilities $p_s$ such that every flow has $\sum_s p_s[A(q_s)-cB(q_s)]<0$. Use the single bounded law $f(u)=\sum_s p_s\mathbf1_{u\le q_s}$. It has strictly positive mean. The layer bounds place even its optimal online reward below $c$ times the prophet. Let $c$ decrease to the program value. This step accounts for the order of optimizing law and policy.

**Single unit.** Here $B(q)=1-(1-q)^n$, $x_i=1-\sum_{h<i}y_h$ in the one live state. For $n>1$, Jiang–Ma–Zhang Lemmas 4.9–4.11 equate this exact program to the boundary recurrence $z_0=1,z_n=0$,
$$nz_{i+1}=(n-1)z_i^{n/(n-1)}-d,\qquad d=1/\mathrm{val}(1,n)-1,$$
on its nonnegative solution. For $n=1$ the ratio is one. At $n=2$, $2z_1=1-d$ and $z_1^2=d$, hence $d=3-2\sqrt2$ and $\mathrm{val}(1,2)=(2+\sqrt2)/4$. As an independent exact check, the optimal first threshold $a$ yields coverage $\min(a,q)+(1-a)q$ when all surviving paths take the last draw. Taking the last draw weakly dominates rejecting it. On $q\le a$ the least ratio is the endpoint limit $(2-a)/2$. On $q\ge a$ the ratio is $[a+(1-a)q]/[2q-q^2]$. At $a=1-1/\sqrt2$ the first limit is $(2+\sqrt2)/4$ and on the second interval the slack at this ratio is a nonnegative quadratic tangent to zero at $q=2-\sqrt2$. Increasing $a$ worsens the endpoint limit and decreasing $a$ worsens coverage at that tangent point. For general $k=n$, taking everything also gives one. The single-unit doubling comparison in Lemma 4.12 alone gives no adjacent comparison for general $k$.
