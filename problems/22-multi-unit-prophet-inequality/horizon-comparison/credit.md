# Which decisions should carry a charge?

Take a shop with $K$ places and $M$ passes. Once the passes run out,
every remaining offer has to be taken to fill the places. No decision
charge is due there. The [clock's price](capacities.md) depends on a
power of the odds of a take. The forced visits have the highest labels,
so excluding them can make an appreciable difference to that price.

[One table](anc/ClockSixtyFiveComparison.lean) proves all three
rows below. Lean checks each local inequality, the joins in time
and the endpoint prices. The conclusions allow different laws and
independent private seeds at the two horizons. In the middle row we
obtain the full numerical bound by excluding the forced decisions.

| Places $K$ | Passes $M$ | Proved coefficient |
| --- | --- | --- |
| 59 to 68 | At least 6,200 | $1/14{,}000$ |
| 63 to 66 | At least 6,200 | $1/400$ |
| 61 to 66 | At least 6,100 | $1/2{,}000$ |

Here $T=K+M-1$. A coefficient $s$ means that the drop between the
two separately optimized guarantees exceeds
$s\sqrt{K/((T+1)(T+1-K))}/T$.

## How to read the table

The [profiles](anc/ClockSixtyFiveProfiles.lean) use 65 places and
6,200 passes as reference values. After the [linear start](anc/ClockSixtyFiveStart.lean),
each of 26 intervals in time uses three quadratic profiles. For
example [the first interval](anc/ClockSixtyFiveBand00.lean)
gives three proofs starting at time $4/21800$. The
[assembly](anc/ClockSixtyFiveComparison.lean) joins all 78 proofs,
checks the sum of the fees and ends at time one. Its theorem
`checked` supplies the local hypothesis in both the
[capacity comparison](anc/Comparison/ClockTest.lean) and
[earlier start](anc/Comparison/Earlier.lean).

Read [the integer test](integers.md) for the proof that each finite
check controls a continuum of real arguments. The example discharges
1,300 previously outstanding pairs in the [formal reduction](anc/ClockSixtyFiveScope.lean).
The other pairs it covers already had a proof of strict decrease.

## The obstruction without the subtraction

The reference number of places is $R=65$. Use degree $14$ and the
exact numbers

$$
 \mu=\frac{15840157728839}{1125899906842624},\qquad
 F=\frac{31064075674436822667}{24544617969169203200}.
$$

$F$ includes all time allowances. Write $Q_P(K)$ for the product in
[the endpoint argument](capacities.md) with $j=13$ and base pass
budget $P$. Put $D=D(K,P)$ and $H=H(K,P)$ as there.
If the full price moment is used, the largest saving permitted by the
scalar inequality is

$$
 \frac{H-F-(K-H)Q_P(K)}{D}.
$$

At $P=6200$ this is less than $0.002454$ for $K=63$ and less than
$0.002371$ for $K=66$. Both are below $1/400$. This failure concerns
a sufficient estimate. It is consistent with strict decrease at the
requested rate.

## Recovering a common fraction

First take $6200\le M\le7500$. The following two inequalities are
the only extra tail calculations. Let $X$ count successes in $7566$
independent trials of success probability $1/76$. Then

$$
 7500\,\Pr(X\le65)\le\frac54,\qquad
 \Pr(X\le79)\ge\frac{18500}{10^6}.
$$

Multiply through by $76^{7566}$. The two sums use respectively the
first 66 and 80 terms $\binom{7566}i75^{7566-i}$.
[The integer proof](anc/Comparison/Credit.lean) checks both sums.

Why can $5/4$ be used here? The proposed scalar tests after reducing
the charge already imply $H\ge F>5/4$, since the remaining charge
and the desired saving are nonnegative. The strict stopped-loss bound
implies that the actual loss is larger than $5/4$. This deduction
does not use the proposed subtraction from the actual charge.
The actual guarantee is at most one.

Apply the [corner comparison](corners.md) with upper budgets
$(66,7500)$. The first binomial inequality ensures that the fraction
of labels put aside at that corner is small enough. The second gives
a lower bound on their share of the fourteenth moment. Hence at least
$1.85\%$ of the full moment can be excluded for the **whole rectangle**.
It is enough to replace $Q_{6200}$ in the two scalar tests by
$0.9815Q_{6200}$. The price used in the local tests stays the same.
See [the formal application](anc/Comparison/Redeem.lean).

For $M\ge7500$ use $Q_{7500}$ without a subtraction. Its factors
are smaller than those of $Q_{6200}$, and the stopped-loss estimate
has increased. This covers arbitrarily many passes.

## Exact margins

For each base pass budget $P$ use the rounded bounds $D_-\le D\le D_+$
and $L\le H$ in [the endpoint checks](anc/Comparison/EndValues.lean).
The test below uses the floor of
$10^9[L-F-D_+/400-(K-L)(1-\theta)Q_P(K)]$, where $\theta$ is the
fraction excluded.

| $P$ | $\theta$ | $K=63$ | $K=66$ |
| --- | ---: | ---: | ---: |
| 6,200 | 0.0185 | 277,102 | 117,450 |
| 7,500 | 0 | 975,282 | 454,639 |

For the range from 61 through 66, apply the
[shorter clock bound](capacities.md#starting-a-little-earlier).
The multiplier is $(62/61)^{13}$. At 6,100 passes use no subtraction
and a saving of $D/2000$. The endpoint margins in billionths,
rounded down, are 2,564,957 and 110,116. For 59 through 68, the
original test at 6,200 passes with saving $D/14000$ has margins
of 20,748 and 7,503,330.

Run `python3 -I -B audit/credit.py` to check these numbers and
the obstruction by exact rational arithmetic. The [Lean proof](anc/Comparison/Credit.lean)
checks the inequalities directly. The numbers in the table are
for the reader and are never supplied as a premise to Lean.
