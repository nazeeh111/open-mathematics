# Can a walk see inside a polymer bridge?

On a honeycomb strip, a single change to a walk's boundary rule predicts the free Ising correlation. We want to take that correspondence one step further. Can it also predict how far a self-avoiding path shifts sideways **between two successive levels it crosses only once**?

[All predictions](results/strip_forecasts.csv) · [Scoring plan](notes/strip-protocol.md) · [Forecast code](src/strip_forecast.py) · [Direct spin check](src/check_strip.py)

**This document records predictions before the new polymer calculation.** We already know the results of the finite obstacle and loop experiments, the strip spectral study, the analytic one-row polymer sum and our continuum calculation. None of the previously measured polymer tables enters the forecast.

## Two ways to walk

Start at a site of the upper edge of a horizontally infinite strip. At each step choose one of three directions with equal probability. An attempt to leave at the bottom ends the walk. Record where it exits.

- In the first experiment, an attempt to leave at the top also ends the walk. Call the probability of a given bottom exit $G$.
- In the second, on each attempted top exit stay put with probability $2/3$, move to the next top site on the left with probability $1/6$ or move to the next one on the right with probability $1/6$. Call the probability of the given bottom exit $P$.

Our strip identity is $S=\sqrt3\,P$, where $S$ is the critical free Ising spin correlation from the start to the last site at that exit. The check uses the classical spin transfer matrix with all $2^h$ spin assignments in a column of $h$ rows. For a strip of eight rows at zero offset, the walk gives **0.116191749509417** for the correlation. The independent spin calculation gives the same value to the displayed precision. This identity concerns the infinite strip with straight edges. It does not assert the same boundary rule in a general domain.

## A prediction for a much rarer object

A polymer bridge starts at one bottom port, never leaves the strip before its final step and ends at a top port. Its weight is $x_0=(2+\sqrt2)^{-1/2}$ per visited vertex. If it crosses an intermediate horizontal level just once, it splits into two bridges. Call the pieces left after every such cut **irreducible**. Counted bridges may have arbitrarily large horizontal excursions.

Predict a bridge's endpoint weight by a fixed multiple of $G^{1/4}S^{3/4}$. Fix the multiple using the elementary geometric series for a single row. This normalization is the only polymer input beyond the choice of model. Strip out the contributions of successive pieces by subtraction. The forecast for an entire bridge's normalized shape does not even require the one-row normalization.

| In a strip of 12 rows | All bridges | Irreducible bridges |
| --- | ---: | ---: |
| Predicted total critical weight | 0.49345021 | 0.00233422 |
| Predicted mean square of the slope | 0.76633708 | 5.03179129 |
| Predicted fourth moment of the slope | 2.79121835 | 52.01507836 |

The slope is horizontal displacement divided by physical height. Our continuum calculation predicts mean squares of 0.68922381 and 4.82456667 respectively. It gives an exact ratio of seven in that continuum model. Fixed lattice heights and continuum cutoffs need not agree. The finite predictions above use the two walk problems, with no continuum moment substituted.

We will report both individual walk rules and the combination, including missed targets. A positive total after subtraction need not mean that every predicted endpoint weight is nonnegative.
