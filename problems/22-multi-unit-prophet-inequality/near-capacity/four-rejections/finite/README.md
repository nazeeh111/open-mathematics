# A single rejection policy for capacities 15 through 999

At the shorter horizon $n=k+3$, the policy below achieves the ratio $r_k=1-51/(200k)$ for every admissible law. At the longer horizon $N=k+4$ an explicit ordinary five-positive-savings law has optimal ratio strictly below $r_k$. Both statements hold for every integer $15\le k<1000$. Run `python3 verify.py` for the integer and rational checks.

## Short horizon

Represent observations by independent uniform *lower* quantiles $U$, with small $U$ assigned to small rewards and randomized positions within atoms. Reject exactly three positions and keep the others. Let $C(z)$ be the expected number of rejections with $U\le z/n$, for $0\le z\le n$. The online expected count of kept observations in the complementary upper layer is $k-z+C(z)$. The corresponding prophet count is $k-z+B(z)$ where $B(z)=\mathbb E\min(3,\operatorname{Bin}(n,z/n))$. Indeed for any realized count $s$ of lower-layer observations, $\min(k,n-s)=k-s+\min(3,s)$. Thus the required inequality at this layer is
$$
 C(z)-r_k B(z)+(1-r_k)(k-z)\ge0. \tag{1}
$$
Integrating over reward heights gives the reward inequality for every nonnegative integrable law, including arbitrary atoms. Online quantile randomization is legal because the law is known.

At chronological step $t$ starting at zero, use row $i=\lfloor(8t+3)/n\rfloor$ of the eight-row [rate table](../three-savings/README.md), numbered from zero. With $j$ rejections still required and more than $j$ draws left, reject if $nU\le a_{ij}(1+1/n)$, where $a_{ij}$ is the table entry in slot column $j$. With exactly $j$ draws left, reject all of them. Stop rejecting when $j=0$. In the stated range all nonforced rate cutoffs are below 14.

If the visiting probability is $v$ and the scaled cutoff is $a$, its contribution to $C(z)$ is $v\min(a,z)/n$. To bound the visit masses, start with probability one at three remaining rejections and propagate the three live coordinates. Each next-state mass is a sum of current masses times nonnegative transition probabilities. Rounding downward at scale $10^{12}$ preserves a lower bound. This bounds $C$ below at each tested point.

Use spacing $1/32$ up to $z=14$. The coverage $C$ is concave. The benchmark satisfies $|B''(z)|=(n-1)\Pr(\operatorname{Bin}(n-2,z/n)=2)/n\le1$ by differentiation of the capped binomial expectation. Its excess above a chord of length $1/32$ is at most $1/(8\cdot32^2)$. Thus (1) throughout each interval follows from the checked excess of this size at both endpoints. The verifier expands the three-term binomial deficit and uses positive rounded powers in the required direction.

For $z\ge14$ let $F$ be the expected forced rejection count. All nonforced rejections are in the lower layer, so $C(z)=3-F(1-z/n)$. The relative count loss is at most $Fq/B_{n,k}(q)$ for $q=1-z/n>0$. The denominator $B_{n,k}(q)$ is concave and vanishes at zero, so $q/B_{n,k}(q)$ is nondecreasing. It is enough to check its upper endpoint $q=1-14/n$. Exactly three rejections occur on every path, so three minus the certified lower bound on nonforced selections supplies an upper bound on $F$. At $q=0$ both original counts vanish.

## Long horizon

Use $X=1-Y$ with the [four-savings mark values and intensities](../four-savings/README.md). At each of the $N$ draws, mark $a$ has probability $\lambda_a/N$ and the remaining probability belongs to zero. Here the total intensity is below $N$. Write $W=\sum a\lambda_a$. For four savings selections from $Y$, write $V$ for the optimal online reward and $P$ for the prophet reward. The optimal ratio on $X$ is
$$
 \frac{k-W+V}{k-W+P}.
$$
This follows by keeping the complement of four rejections. Both optima may be required to use all positions allowed, since both laws are nonnegative. The verifier upper-bounds $V$ by the order-preserving Bellman update rounded upward, and lower-bounds $P$ by summing the capped binomial counts over the five layer widths. In each count, the binomial deficit is a survival power times a cubic with nonnegative coefficients. An upper survival bound therefore gives a lower prophet bound. The comparison uses exact cross multiplication with the positive denominator.
