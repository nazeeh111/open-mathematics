# Finite bridge for the second interior comparison

For every integer $70\le k<10000$,
$$
\operatorname{val}(k,k+3)<\operatorname{val}(k,k+2).
$$
Run $\texttt{python3 verify.py}$ here to check the integer and rational inequalities. The upper certificate uses the same [three-rejection law](../upper-instance/README.md) throughout.

## A finite two-selection policy

For $n$ iid observations in $[0,1]$, the verifier bounds the additive regret of the following two-selection policy. Write an upper quantile as $U$, uniform on $[0,1]$, with high values at low $U$. Randomize within any atom using the known law. The policy accepts at a threshold $a/(1000n)$ with two slots left or $b/(1000n)$ with one left. Phases end after $\lfloor np/100\rfloor$ draws, where the endpoints $p$ and respective rate numerators are

| $p$ | $a$ | $b$ |
| ---: | ---: | ---: |
| 15 | 1895 | 1100 |
| 30 | 2335 | 1169 |
| 45 | 3192 | 1340 |
| 60 | 3639 | 1556 |
| 75 | 4735 | 2753 |
| 87 | 6064 | 4150 |
| 95 | 8030 | 5357 |
| 100 | 10048 | 7089 |

Within a phase of length $L$, put $\alpha=a/(1000n)$ and $\eta=b/(1000n)$, and let $u_2,u_1$ be the probabilities of having two or one slot at its start. At its end they are
$$
u_2'=u_2(1-\alpha)^L,\qquad
u_1'=u_1(1-\eta)^L+
\frac{a}{a-b}u_2\left((1-\eta)^L-(1-\alpha)^L\right).
$$
These follow by summing the geometric transitions from two slots to one. The expected phase-selection counts are $y_2=u_2-u_2'$ and $y_1=u_1+y_2-u_1'$. For a layer of real upper quantile mass $q=z/n$, expected accepted count in this phase is
$$
 y_2\min(1,1000z/a)+y_1\min(1,1000z/b).
$$
This follows by independence of the fresh quantile from the current slot count. Adding the phases yields a concave piecewise-linear function $A_n(z)$.

The prophet count $B_{n,2}(z/n)$ has second derivative with respect to $z$ of absolute value at most one. Indeed the second derivative in $q$ is $-n(n-1)\Pr(\operatorname{Bin}(n-2,q)=1)$ and $q=z/n$. Between grid points spaced $1/20$ apart, the prophet count lies above its chord by at most $1/3200$. Since $A_n$ lies above its own chord, the maximum slack between the endpoint slacks increases by at most $1/3200$ between grid points.

An optional simplification in the integer check uses
$$
B_{n,2}(z/n)\le B_{500,2}(z/500)\qquad( n\ge500,\quad 0\le z\le 10.05).
$$
At fixed total Bernoulli mean $z$, averaging two Bernoulli parameters while preserving their sum increases their product. The expected capped count decreases, since the coefficient of this product conditional on the other variables is a nonpositive second difference of $h\mapsto\min(2,h)$. Start with 500 equal parameters plus zero parameters and repeatedly average all adjacent pairs. The sum is preserved and the parameters converge to the equal vector of length $n$, proving the comparison.

The verifier encloses the phase survival powers by exponentiation with fixed-point rounding down and up, then propagates interval bounds using the displayed phase formulas. All coefficients in the slot-one update are nonnegative, including the difference of survival powers since $a>b$. Conservative mass lower bounds yield conservative coverage lower bounds. At grid points from $0$ through $10.05$, the slack is at most $47/250-1/3200$. Above $10.05$ the policy layer count is the total expected selection count because every threshold rate is at most $10.048$. Capping the prophet by two gives slack at most $47/250$ there. Integrating over heights in $[0,1]$ proves
$$
\beta_{n,2}\le47/250\qquad(70\le n<10000),
$$
where $\beta_{n,2}$ is the worst additive regret for two online selections and any iid law supported on $[0,1]$.

## Translating to the two-rejection side

Normalize the original law at horizon $k+2$ to unit mean and put $Y=(1-X)_+$. Use the preceding policy to reject positive savings $Y$ in the first $k$ draws, and make any further rejections required to reach exactly two among the last two draws. Conditional on the first $k$ draws, each required rejection in the reserved draws costs one in expectation. A policy selection of zero savings can be ignored while keeping the same virtual slots. Offline rejection cost is at least two minus the expected top-two savings on all $k+2$ draws.

When a draw is added to $t$ iid observations the increase in the prophet's capped count at a layer with probability $q$ is
$$
 q(1+(t-1)q)(1-q)^{t-1}
 \le \frac{x(1+x)e^{-x}}{t-1}
 \le \frac{15}{16(t-1)},\qquad x=(t-1)q.
$$
The last bound uses $x e^{-x}\le1/e$, $x^2e^{-x}\le4/e^2$, and $e\ge8/3$. Integrating over savings heights and adding the two increments bounds the additive regret at horizon $k+2$ by
$$
D_k=\frac{47}{250}+\frac{15}{16}\left(\frac1{k-1}+\frac1k\right).
$$
The original prophet at horizon $k+2$ has expected reward at least $k$, by considering the first $k$ observations. Thus $\operatorname{val}(k,k+2)\ge1-D_k/k$.

At horizon $N=k+3$, use the complement $X=1-Y$ of the fixed top-three savings law from [the hard instance](../upper-instance/README.md). Its total expected body sum is $N-W$, with $W>3$, so its original prophet reward is below $k$. The verifier checks that the additive three-selection savings gap is greater than $D_k$. For $N<600$ it uses the exact finite prophet and an upward-rounded online recurrence. For $N\ge600$ it uses the same law's certified Poisson prophet bound and common-refinement online bound. Consequently its original relative regret exceeds $D_k/k$, establishing the strict adjacent comparison.
