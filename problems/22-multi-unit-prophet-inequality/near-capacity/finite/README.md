# First interior diagonal at finite capacity

The exact verifier proves $\operatorname{val}(k,k+2)<\operatorname{val}(k,k+1)$ for $3\le k<5000$. The neighboring results cover $k=2$ and $k\ge5000$ separately. Run `python3 verify.py` from this directory to check the finite cases.

## One rejection for $3\le k\le37$

Write $n=k+1$ and represent each draw by its uniform upper quantile, randomizing uniformly within the quantile interval for any atom. Use deterministic thresholds $1\ge a_1\ge\cdots\ge a_n=0$: before the lone rejection accept quantiles at most $a_i$, and after it accept everything. Write $p_i=\prod_{j<i}a_j$ for the probability the rejection is still available, and $S_i=\sum_{j=i}^n p_j$, including $p_{n+1}=S_{n+1}=0$. For quantiles in the top $q$ fraction, the online acceptance count has expectation
$$
nq-\sum_{i=1}^np_i(q-a_i)_+,
$$
while the prophet acceptance count has expectation $nq-q^n$. On $a_i\le q\le a_{i-1}$ (put $a_0=1$), subtracting $r$ times the prophet count from the online count gives
$$
rq^n-\bigl[S_i-n(1-r)\bigr]q+S_{i+1}.
$$
For fixed $S_{i+1}$ this polynomial is nonnegative on the entire nonnegative half line if
$$
S_i\le n(1-r)+nr\left(\frac{S_{i+1}}{(n-1)r}\right)^{(n-1)/n}.
$$
Indeed, if the linear coefficient is nonnegative the assertion follows term by term. Otherwise differentiating gives the minimum, and imposing its nonnegativity yields the displayed condition.

We construct provisional $S_i$ backward from $S_{n+1}=0$ by rounding the right side down in rational units. Define provisional $p_i=S_i-S_{i+1}$. The verifier checks that all these masses are positive, $p_1\ge1$, and $p_i/p_{i-1}$ decreases in $i$ with $p_2/p_1\le1$. Hence $a_i=p_{i+1}/p_i$ is a valid threshold array. Dividing all masses by $p_1$ makes the first mass one and gives the actual survival probabilities of this policy. The pre-normalization layer loss $\sum_i p_i(q-a_i)_+$ is nonnegative, so reducing it preserves every layer guarantee. Integrating over reward heights proves the ratio lower bound for every iid law.

The trial ratio $r$ in each case is the smallest multiple of $10^{-5}$ strictly exceeding the certified online-to-prophet ratio upper bound from the next section. The verifier computes the backward step by integer power comparisons.

## The two-rejection law for every finite case

Write $n=k+2$ and use $X=1-Y$. The variable $Y$ equals $1$ and $u$ with probabilities $h/n$ and $m/n$, respectively, and is zero otherwise. Use $(h,m,u)=(3/2,5/2,13/20)$ at $k=3$ and $(11/10,7/2,9/20)$ otherwise. On this law, the ratio for accepting $k$ draws is
$$
\frac{n-2-h-mu+V_{n,2}(Y)}{n-2-h-mu+P_{n,2}(Y)},
$$
where $V$ and $P$ are the optimal online and prophet savings from two rejected draws. The Bellman update for $V$ is monotone in its input vector and preserves the ordering by number of slots, so rounding its entries upward after every update preserves an upper bound.

The offline savings are $(1-u)B_n(h)+uB_n(h+m)$ for $B_n(z)=2-2(1-z/n)^n-z(1-z/n)^{n-1}$. The verifier bounds both powers upward by fixed-point exponentiation with upward rounding and then rounds the resulting weighted sum downward. The ratio uses the online upper bound and the offline lower bound. All comparisons use integers or exact fractions.

## One rejection for $38\le k<5000$

The parent argument bounds the relative one-rejection regret by $(\beta_k+1/(k+1))/k$, where $\beta_k$ is the sharp bounded one-selection additive gap. The parent verifies $\beta_j\le1/8$ for $j\ge5000$. This gives the same bound for all $k$ by divisibility: for a law with CDF $F$ on $[0,1]$, simulate an iid block of $m$ observations with CDF $F^{1/m}$ conditional on its maximum, at each of the $k$ short draws. A short policy can mimic any one-selection policy on the long sequence, taking the block maximum when the long policy makes its selection. The short online value is at least the long online value, and both prophets have the same expected maximum. Taking suprema over $F$ gives $\beta_k\le\beta_{mk}$. Choose an integer $m$ with $mk\ge5000$. The verifier checks the resulting ratio lower bound against the explicit hard law at every remaining finite capacity.
