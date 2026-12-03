# How many adjacent horizons give a strict decrease?

Write $r=n-k>0$ and $v(k,n)=\operatorname{val}(k,n)$. There is an absolute constant $c>0$ such that at **every finite horizon**
$$
 c\sqrt{\frac{r}{kn}}\ \le\ 1-v(k,n)\ \le\ \frac12\sqrt{\frac{r}{kn}}. \tag{1}
$$
In particular, for $1\le R\le k$, at least $c'\sqrt R$ of the steps from $k$ to $k+R$ draws give strict decrease, for an absolute $c'>0$. This is a count of steps for the exact infima over all laws. It leaves their individual signs undetermined at the other horizons.

## A policy for the upper bound on the deficit

For any admissible law, flag its top $k/n$ quantile, using independent randomization at a tie to give flag probability exactly $k/n$. Write $w$ for the conditional mean of a flagged draw and $t$ for the splitting threshold. The prophet reward is bounded by $kt+n\mathbb E(X-t)^+=kw$, by charging a base price $t$ for each selected draw. The online policy takes the first $k$ flags. Conditional on all flag indicators its expected reward is $w\min(k,L)$, where $L\sim\operatorname{Bin}(n,k/n)$ is the number of flags. Its relative shortfall is therefore at most $\mathbb E(L-k)^+/k\le\sqrt{kr/n}/(2k)$ by centering and Cauchy–Schwarz. This proves the right side of (1).

## A uniform additive gap

Set $a=\min(k,r)$ and $s=\sqrt a$, so $n\ge2a$. Draw IID marks $Y$ equal to $1$ with probability $a/n$, to $1/2$ with probability $s/(4n)$, and zero otherwise. For an online policy with $a$ slots, the prophet's expected advantage is at least $c_0 s$, uniformly in $a,n$.

The rare middle mark has a precedent in the three-point lower bound at half capacity in Arlotto and Gurvich, Lemma 1 (Kleinberg’s example). Here the two positive frequencies depend on both the horizon and the smaller of the selection and rejection capacities. [Arlotto and Gurvich, *Uniformly Bounded Regret in the Multisecretary Problem*](https://doi.org/10.1287/stsy.2018.0028)

To prove this for large $a$, split the draws into blocks of sizes $n_1=\lfloor n/2\rfloor$ and $n_2=n-n_1$. Let $H_i,M_i$ count unit and half-unit marks in block $i$, and $h_i=n_i a/n$. With probability bounded below by an absolute constant, the first block satisfies
$$
 |H_1-h_1|\le s/4,\qquad s/16\le M_1\le s/4.
$$
Two future events likewise have probabilities bounded below by an absolute constant $\eta>0$:
$$
 H_2-h_2\ge s/4,\qquad\text{or, separately,}\qquad
 H_2-h_2\le-3s/4\ \text{ and }\ M_2\le s/4 .
$$
Here are explicit constants for $s\ge10^4$. Write $\sigma_i^2=h_i(1-a/n)$. Then $0.49s\le\sigma_i\le s$ and $\sigma_2\ge s/2$. The binomial normal approximation for $(H_i-h_i)/\sigma_i$ has distribution-function error at most $1/\sigma_i$. Indeed, the absolute third centered moment of a Bernoulli summand is at most its variance, and the IID Berry–Esseen constant is less than one. [Shevtsova, *On the absolute constants in the Berry–Esseen type inequalities for identically distributed summands*](https://arxiv.org/abs/1111.6554)

For a standard normal, the interval $[-1/4,1/4]$ has probability greater than $0.175$, the interval $[1/2,1]$ has probability greater than $0.1$, and $[-2,-3/2]$ has probability greater than $0.025$ (use the minimum density on each interval). These bound the first central event and the two one-sided future high-count events before approximation error. The first medium count has mean between $0.12s$ and $s/8$ and variance at most $s/8$. Chebyshev gives first medium failure probability at most $50/s$ by using distance $s/20$. The second medium mean and variance are at most $0.13s$, so its upper-tail failure probability is at most $10/s$. Subtracting the failure probabilities and the normal approximation errors gives probability at least $0.15$ for the good first block and at least $\eta=0.02$ for each future event.

Fix a first block satisfying the displayed bounds and condition on it and the policy's randomization through its end. Write $A$ for the number of half-unit marks already taken. On the first future event the prophet gets $a$ unit marks, so the gap is at least $A/2$. On the second event all positive marks fit: $H_1+H_2\le a-s/2$ and $M_1+M_2\le s/2$. The prophet's advantage is then at least $(M_1-A)/2$. These future events are disjoint and independent of the past. On the good first block their total conditional contribution is at least $\eta M_1/2$. This proves the additive lower bound $s/12000$ whenever $a\ge10^8$, because $0.15\cdot0.02/32>1/12000$.

For each of the finitely many smaller integers $a$, use the first-block event of exactly one half-unit mark and no unit mark. In the second block either at least $a$ unit marks arrive, or no positive mark arrives. All three probabilities have positive infima over integer $n\ge2a$. They are positive at each such $n$ because $n_2\ge a$ and zero has positive probability. As $n\to\infty$ the two counts in either block tend to independent Poisson variables of means $a/2$ and $s/8$, respectively (the multinomial probability generating function tends to their product). Accepting or rejecting the first half-unit costs at least $1/2$ on one of the two future events. Taking the minimum of these finitely many lower bounds after dividing by $\sqrt a$ proves the uniform claim.

## From the example to the infimum and the adjacent signs

When $a=k$, use $X=Y$. When $a=r<k$, use $X=1-Y$. In the latter case, a complete $k$-selection policy on $X$ rejects exactly $r$ positions, which is a complete $r$-selection policy on $Y$. The reward on $X$ equals $\sum_i X_i-r$ plus the reward on $Y$ at those positions. The same identity holds for the prophet, so the additive gaps agree. Optimal policies may fill any remaining slots at the end when forced because all rewards are nonnegative. In both cases the prophet benchmark on $X$ is positive and at most $k$. Thus $1-v(k,n)\ge c_0\sqrt a/k$, proving (1) since $kr/n\le a$.

For every law, its online value at $t+1$ draws is at least its value at $t$ draws. Deleting one uniform position retains in expectation a fraction $t/(t+1)$ of a prophet's chosen reward, giving $P_t\ge tP_{t+1}/(t+1)$. Consequently $v(k,t+1)\ge t v(k,t)/(t+1)$, and each positive decrement is at most $1/(t+1)$. The total signed decrement through $k+R$ equals $1-v(k,k+R)\ge c_0\sqrt R/k$ for $R\le k$. Even allowing intervening increases, at least $c_0\sqrt R$ steps must therefore decrease strictly.

The same argument localizes the decreases. Reduce $c_0$ if necessary so $0<c_0<1$ and take $m=\lfloor c_0^2 R\rfloor$. By (1), $1-v(k,k+m)\le\sqrt m/(2k)$, also valid at $m=0$. Thus the net drop from $k+m$ through $k+R$ is at least $c_0\sqrt R/(2k)$ and at least $c_0\sqrt R/2$ steps in that interval are strict.

There is also a conclusion in which the rejection counts are fixed before capacity grows. By the [fixed-rejection limit](fixed-rejections.md), the Poisson additive constants $\gamma_r=\lim_{k\to\infty} k[1-v(k,k+r)]$ satisfy $c_0\sqrt r\le\gamma_r\le\sqrt r/2$. Set $\gamma_0=0$. For each Poisson mark law on $[0,1]$ the prophet gains at most one from an extra slot and the online optimum cannot decrease. Taking suprema gives $\gamma_{r+1}-\gamma_r\le1$. Telescoping implies that at least $c_0\sqrt R$ indices $0\le r<R$ have $\gamma_{r+1}>\gamma_r$. Each such fixed index satisfies $v(k,k+r+1)<v(k,k+r)$ for all sufficiently large $k$. This gives infinitely many eventually strict diagonals, without identifying every diagonal.

The [Lean 4 check](growing-lean/README.md) verifies the signed telescoping and counting implication for arbitrary finite real sequences. The probability estimates and prophet comparisons are proved above.
