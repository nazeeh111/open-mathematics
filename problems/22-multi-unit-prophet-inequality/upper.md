# Four-draw upper certificate with two selections

Take four independent draws from the following law. The weights in the first four rows are conditional on the draw being an ordinary atom. Multiply them by $(1-10^{-8})$ for the unconditional probabilities. The last row gives its unconditional probability.

| Value | Weight |
| ---: | ---: |
| 0 | 0.321655 |
| 0.447136 | 0.093525 |
| 0.666389 | 0.311961 |
| 1 | 0.272859 |
| 20,100,400 | $10^{-8}$ |

Every decimal in the table denotes an exact rational. A capped search evaluated 19,910 limiting objectives in which a rare atom contributed a fixed mean per draw. The table uses one rational finite-law replay of the best candidate. All computations below use the finite law.

For $t$ remaining draws and $j$ available selections, let $V_{t,j}$ be the optimal online expectation. Set $V_{0,j}=V_{t,0}=0$. Upon observing $x$, skipping yields $V_{t-1,j}$ in expectation and accepting yields $x+V_{t-1,j-1}$. Independence makes these continuation values depend only on the two counts, so backward induction gives
$$
V_{t,j}=\sum_x \Pr(X=x)\max\{V_{t-1,j},x+V_{t-1,j-1}\}.
$$
The offline expectation $P$ sums the two largest values for each ordered outcome, weighted by its product probability.

Writing $V_{4,2}$ and $P$ over the common denominator $10^{62}$, the respective numerators are

```text
215942539994572437773134719330826081676792915065399363407910571
237781467545269029790523531257957523462339066918477039615986742
```

Their quotient is approximately $0.90815546822824247574$, strictly below $91/100$. This gives an upper bound for the infimum over i.i.d. laws.

Run `python3 upper.py` to compute both expectations with exact fractions. The script enumerates all $5^4=625$ ordered outcomes and also replays the Bellman policy on those outcomes to check its expectation. Run `nstack-extra lean +leanprover/lean4:v4.19.0 Upper.lean` to check the scaled-integer recurrence and the exact cross-product inequality. The Lean calculation obtains the offline value from the weighted zero- and one-exceedance counts across the support gaps. The Lean axiom audit reports no axioms for law normalization, prophet positivity, the two exact numerators, and the strict inequality.
