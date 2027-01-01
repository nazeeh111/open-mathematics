# What does losing one draw cost?

[Read the paper](comparison.pdf) · [LaTeX](comparison.tex) · [Source archive](arxiv.tar.gz) · [Verification](review.md) · [Correction](correction.md)

**ORdős Problem 58.** The paper gives a computer-assisted proof of
strict decrease and the lower bound with coefficient $1/400$.
Two cost estimates still use computations outside Lean. The general
result is an unrefereed author claim.

Suppose a shop has five places left and will hear 23 offers. It can pass
on 18. With only 22 offers, it can pass on 17. One way to use the
23-offer strategy is to let it record a single pass without seeing an
offer. If it fills all five places early, it can record that pass at
the end. The difficulty comes if the strategy runs out of passes first.
It then needs every remaining offer, but the shop is one offer short.

The question is whether this difficulty can erase the advantage of
finishing a draw earlier. The benchmark changes too. At each horizon
it is the expected sum of the best five offers in that many draws.
The quantity being compared is the **worst guaranteed fraction of that
benchmark**. A single distribution can give a larger fraction after the
extra draw even when the worst guarantee goes down.

## Reading the proof

1. Sections 2 and 3 of [the paper](comparison.pdf) construct a rule
   for the longer game and adapt it to one fewer offer. The same
   construction works against every shorter law.
2. Sections 4 to 7 compare the cost of the missing offer with the
   amount available to pay for it. Appendix A proves the lower
   estimate on that amount. Appendix B explains the cost calculations.
3. [The correction](correction.md) gives an exact example of an error
   in the previous second calculation. The archive here contains the
   repaired code. All 21,118 rows have been recomputed.

The [formal reduction](anc/ClockSixtyFiveScope.lean) leaves 11,295,090 comparisons
for weak and strict monotonicity. The stronger bound has a different
formal range. To locate the proof used for five places and 22 versus
23 offers, run `python3 -I -B audit/cases.py 5 22` from this directory.
The same command without the two numbers checks coverage of the
whole reduction against the external computations.

## How many reward values do we need?

Suppose there are 100 draws and 90 places. How many different rewards
are needed to put the best online rule below the unrestricted
guarantee at 99 draws? [Corollary 9.2](comparison.pdf#page=23)
shows that 267 values suffice. For $n$ draws and $k<n$ places the
bound is

$$
 1+\left\lceil 80\sqrt{(n-1)(n-k)/k}\right\rceil .
$$

The grid fixes the probabilities before the rewards are chosen.
Averaging rewards between consecutive ranks on this grid cannot
help the online player. The key is to control how much this costs
the prophet, especially for very rare rewards. [Theorem 9.1](comparison.pdf#page=21)
gives the order of the worst interpolation error for every $k,n$.
It does not assert that every witness needs this many values.

[Section 9.2](comparison.pdf#page=24) also gives finite certificates
for the worst guarantee across **all** horizons. To try three
choices, run

```sh
python3 -I -B anc/layers.py 3 16 1/50 --prefix
```

The program checks a law and a mixture of policies with rational
arithmetic. The last number limits the error between grid points.
There is a separate allowance for horizons beyond 16. The
`--prefix` option checks the earlier horizons too, so the last
line does not depend on the monotonicity theorem. See the
[verification notes](review.md#rational-bounds-for-every-horizon) for
precision and runtime.

## How a restriction can reverse the answer

Suppose the odds of exceeding any two reward levels are either equal
or differ by a factor of at least 16. Ignore probabilities zero and
one in this condition. The rewards can have any size and there can be
infinitely many of them. The condition is imposed at both horizons.

With **nine places**, the worst guarantee in this class **increases**
from 23 to 24 draws by more than $1/400000$. For 23 draws put 39
zeros, 45 sevens and 7 copies of 46 in a bag and draw with replacement.
Even the optimal policy gets a ratio below $508/523-1/400000$. For
24 draws the ten rows of [Table 1](comparison.pdf#page=19) supply
rules that guarantee at least $508/523$ for every law in the class.

The adversary can choose a new distribution at the longer horizon.
This is stronger than a reversal for one fixed law. It also shows why
the class of laws matters. Any attempt to turn the 23-draw witness
into a 24-draw law with as low a ratio must create two closer odds.
Changing reward sizes in order, conditioning on an interval, taking
order statistics, and rescaling all odds preserve the separation.

See [Section 8](comparison.pdf#page=17) and the [exact arithmetic](anc/spacing.py).
A [two-choice example](odds.md) treats a narrower family with a single
adjustable parameter. Both restrictions leave the original ORdős
question about all laws unchanged.

## New arguments in the formal work

* [One corner of a rectangle](corners.md) bounds the share of charges
  that can be removed because the final decisions are forced.
* [Two paths](paths.md) give an alternative comparison. One path
  records the decisions in the longer game. A second path records
  the value of one extra offer in the shorter game.
* [Ordering the decisions](order.md) shows why the probability of
  taking an offer increases weakly with the number of places at
  a fixed pass budget. The resulting comparison uses a whole
  column of decision probabilities at once.
* [A bounded interval](levels.md) suffices to check a local inequality
  for that second comparison. Its universal cost estimate remains open.
* [Four corners](rectangles.md) suffice to check a local bound on
  a whole rectangle of budgets. One more supporting line handles
  arbitrarily many passes. The note explains what is still needed.
* [A random clock](clock.md) removes a rounding allowance in that
  approach. It is enough to bound the cost when the expected value
  of one extra offer increases.
* [Checking a table](integers.md) explains how integer inequalities
  control every real value between entries and every number of passes
  beyond a fixed starting point.
* [Two selection budgets](capacities.md) explain how to reuse one
  passing table at every capacity between two endpoints.
* [Which decisions should carry a charge?](credit.md) explains how
  excluding forced decisions from the price gives the $1/400$ bound
  for 63 through 66 places and at least 6,200 passes. The
  [complete example](anc/ClockSixtyFiveComparison.lean) checks the
  local inequalities as well as the two endpoint prices.

## One piece of information matters

Write $N$ for the longer horizon, $K$ for the number of places and
$M=N-K$ for the number of passes. The
[threshold argument](../threshold-duality/duality.pdf) supplies a policy
at the longer guarantee $r$. At a particular sequence of decisions,
let $y/M$ be the probability that the simulated pass is still due.
We know the sequence of takes and passes. We have not been told which,
if any, was simulated.

The two possible next decisions start at the **same** $y$. This matters
even when the policy makes its next choice using only the two remaining
budgets. Different decision sequences can have different values of $y$.

Write $p$ for the probability of a take. In the
[deletion rule](../monotonicity/monotonicity.pdf) the next values $w$
on a take and $z$ on a pass satisfy

$$
 y=pw+(1-p)(1+z),\qquad
 z=(M-1)(w/M)^{M/(M-1)} .
$$

If $y<1-p$, the rule finishes the deletion now whenever it is pending,
and both new values are zero. Otherwise $0\le 1+z-w\le1$.

Let $Z$ be the expected value of $y$ on running out of passes first,
counting zero on all other paths. Thus $Z/M$ is the probability that
one offer is missing when every remaining offer is needed. The amount
available to cover this cost is $C=K(1-r)$. For **every** law in the
shorter game, the [transfer argument](../uniform-lower-bound/reach.pdf)
gives

$$
 M V_{\rm short}\ \ge\ M r P_{\rm short} + (C-Z)\,\mathbb E X .
$$

Here $V$ is optimal online reward and $P$ is the actual prophet's
reward, both in expectation. When $C\ge Z$, dividing by the shorter
benchmark and using $P_{\rm short}\le(N-1)\mathbb E X$ gives a gain
of at least $(C-Z)/(M(N-1))$. This is why the distributions can be
optimized separately.

## How one line tests all take probabilities

Use a positive scale $h$. With $b+1$ passes left before the decision,
set $x=h(z-b)$ and $g=h(1+z-w)$. The three positions on the number
line are

| Situation | Position | Passes left |
| --- | --- | --- |
| A pass | $x$ | $b$ |
| A take | $x-g$ | $b+1$ |
| Before the decision | $x-pg$ | $b+1$ |

Let $U$ and $V$ be convex upper bounds on the remaining cost at
$b$ and $b+1$ passes. The table gives a line $L$ below $V$, plus a
distance $d\ge g$. It is enough to check the following inequality at
every nonnegative $\lambda$, for a chosen coefficient $\mu\ge0$ and
integer $j\ge0$.

$$
 M[U(x)-L(x)]+\lambda K[V(x-d)-L(x-d)]
 \le \mu\lambda^{j+1}.
$$

Indeed put $\lambda=Mp/(K(1-p))$ and multiply by $(1-p)/M$.
The two values of the line average to $L(x-pd)\le V(x-pd)$.
Convexity says that $pV(x-t)-V(x-pt)$ is nondecreasing in $t\ge0$.
Reducing $d$ to $g$ therefore gives

$$
 (1-p)U(x)+pV(x-g)
 \le V(x-pg)+\frac{\mu(1-p)}{M}
          \left(\frac{Mp}{K(1-p)}\right)^{j+1}.
$$

The last term is a charge for that decision. When we add the
inequalities along the tree with their visit probabilities, the
intermediate values cancel. At a forced stop the last function covers
the cost. At exhaustion or after the deletion has been completed,
nonnegativity suffices. The labels of the longer policy bound the
expected sum of the charges by

$$
 r\mu\prod_{i=0}^{j}\frac{1+i/K}{1-i/M},\qquad j<M.
$$

The bound follows by conditional Jensen and a beta integral. In
particular the table need not know the take probabilities of the
optimal policy.

## What the formal proof needs

* [Support](anc/Comparison/Support.lean) and
  [Bound](anc/Comparison/Bound.lean) prove the one-line argument, the
  change of distance and the sum over a whole tree.
* [Cell](anc/Comparison/Cell.lean), [Packed](anc/Comparison/Packed.lean),
  [Pricing](anc/Comparison/Pricing.lean) and
  [Block](anc/Comparison/Block.lean) turn integer comparisons into
  inequalities on whole intervals of positions and prices.
* [Jump](anc/Comparison/Jump.lean), [Geometry](anc/Comparison/Geometry.lean),
  [Interpolation](anc/Comparison/Interpolation.lean) and
  [Tile](anc/Comparison/Tile.lean) bound the actual distance at each
  decision throughout a rectangle of budgets.
* [Row](anc/Comparison/Row.lean) checks for gaps between intervals
  and treats both infinite ends. [Path](anc/Comparison/Path.lean)
  connects the rows.
* [Bill](anc/Comparison/Bill.lean), [Scale](anc/Comparison/Scale.lean)
  and [Quote](anc/Comparison/Quote.lean) compare the resulting cost
  with the [stopped loss estimate](../stopped-moment/moment.pdf).
* [Apply](anc/Comparison/Apply.lean) and
  [Certificate](anc/Comparison/Certificate.lean) connect the proof to
  the original infima, including the version with different private
  random seeds at the two horizons.

The test deliberately has two targets. A table with zero requested
saving is sufficient for monotonicity. The strict lower estimate on
$C$ then gives strict decrease. The stronger test asks to save
$2500$ millionths of $D=\sqrt{KM/N}$. Dividing $D/400$ by $M(N-1)$
gives the proposed numerical lower bound.

The sufficient range used here is $K\ge5$, $M\ge18$, $K<44M$ and
$KM<1849(K+M)$. It overlaps results already proved in other files.
A proof that **every** needed pair has a valid table, or a separate
bound covering it, is an additional mathematical obligation.
