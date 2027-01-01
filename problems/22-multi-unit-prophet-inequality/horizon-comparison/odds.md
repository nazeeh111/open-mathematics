# Why rescaling all the odds cannot prove monotonicity

An approach to the problem is to group laws into families. Keep the share
of the mean coming from each reward level fixed and multiply all the tail
odds by a common factor. If the worst guarantee in each family went down
with the horizon, taking the infimum over families would give the desired
comparison.

**This fails even when each horizon chooses its own best scale for the
adversary.** Here is a family of three-value laws for which the worst
guarantee with two places goes *up* from six to seven draws. This is a
restriction on an approach to the problem. The unrestricted infima for
two places [decrease strictly](../two-choice-kernel/).

## Two stakes

For any $x>0$ put $p=x/(1+x)$, $q=x/(200+x)$. Pay $a=1/(2p)$
with probability $p$, and add $b=1/(2q)$ on a subset of probability
$q$ of the paying outcomes. The possible rewards are $0,a,a+b$.
Each stake contributes half of the mean. The odds of receiving
the two stakes are $x$ and $x/200$.

Let $V_n(x)$ and $P_n(x)$ be the optimal online and prophet expectations.
The following rational bounds separate the **two infima**.

$$
\inf_{x>0}\frac{V_6(x)}{P_6(x)}
\le \frac{46814590431909}{51177963298492}
<\frac{2287}{2500}
\le \inf_{x>0}\frac{V_7(x)}{P_7(x)} .
$$

## Proof

For either horizon the prophet collects each stake on at most two
draws, giving priority to observations that pay both. Consequently

$$
 P_n=a B_n(p)+b B_n(q),\qquad
 B_n(u)=2-2(1-u)^n-nu(1-u)^{n-1}.
$$

With $j$ places and $s$ passes left write $U_{j,s}$ for twice the
expected reward in excess of $j$. Both boundary values are zero
when the rule accepts every offer after the last pass. Consider a rule
that takes either positive reward ($r=1$) or takes only the larger
reward ($r=200$). Conditioning on this draw gives

$$
 U_{j,s}=\frac{r+1+xU_{j-1,s}+rU_{j,s-1}}{r+x}.
$$

Maximizing over $r$ gives the unrestricted optimum. Passing on zero
and taking the highest reward are always optimal since the marginal
value of a slot lies between zero and the highest possible reward.
A random choice cannot improve a maximum. At $x=1$ the maximizing
values of $r$ for $s=1,2,3,4$ are $(1,200,200,200)$ at $j=1$ and
$(1,1,1,1)$ at $j=2$, allowing ties. Substitution gives the first
fraction above.

For seven draws it suffices to give a rule. Each rule below takes
the larger reward and passes on zero in the interior. The second
column says when it also takes the smaller positive reward.
Use $x=(A+Bz)/(C+Dz)$ with $z\ge0$ in each row.

| Range of $x$ | Take the smaller reward if | $(A,B,C,D)$ | Least coefficient |
| --- | --- | --- | ---: |
| $(0,1/2]$ | $j=2$ or $s=1$ | $(0,1,2,2)$ | 62853332379679072464 |
| $[1/2,3/4]$ | $j=2$ or $s=1$ | $(2,3,4,4)$ | 47266791447136068268764 |
| $[3/4,1]$ | $j=2$ or $s=1$ | $(3,4,4,4)$ | 47266791447136068268764 |
| $[1,2]$ | $j=2$ | $(1,2,1,1)$ | 10706653716910175 |
| $[2,\infty)$ | $j=2$ and $s\le2$ | $(2,1,1,0)$ | 852 |

The last column is the minimum over the 13 coefficients in $z$ of

$$
 (C+Dz)^{12}[(1+x)(200+x)]^6
 \left[2500(4+U_{2,5})-4574P_7(x)\right].
$$

To check the degree, each recursion step uses one linear denominator
and there are at most six steps before a boundary. In the prophet
formula $B_7(u)$ has a factor $u$ that cancels the factor in the
stake. Thus multiplying by $[(1+x)(200+x)]^6$ gives a polynomial in
$x$ of degree at most 12. The substitution and the remaining factor
then give a polynomial in $z$ of degree at most 12. Positivity of all
coefficients proves the required sign throughout each interval.
Finite right endpoints reached as $z$ tends to infinity are covered
also by continuity. This proves the assertion.

[The exact check](audit/odds.py) uses the original rewards and the
binomial sum. It recovers each polynomial by rational interpolation
at 13 arguments and tests its coefficients. Run `python3 -I -B audit/odds.py`
from this directory. A grid of trial values of the ratio alone would
give no lower bound on the seven-draw infimum.
