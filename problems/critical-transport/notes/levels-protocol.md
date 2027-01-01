# Which two levels does a polymer cross only once?

Pick two distinct interior levels uniformly at random, independently of a critical honeycomb bridge in an infinitely long strip. Keep the trial only if the path crosses **each** chosen level exactly once. Where are the two levels in retained trials?

The prediction uses a free Ising magnet and a walk killed when it leaves the strip. In **128 rows** there are **8,001 pairs**. The forecast assigns **14.50554%** in total to pairs with the lower level in the bottom quarter and the upper one in the top quarter.

[All 10,419 forecasts across three sizes](../results/level_forecasts.csv) · [Input profiles summed over offsets](../results/level_kernels.csv) · [Generate them](../src/levels_predict.py)

## What is known beforehand

The earlier fixed-height bridge calculations through 16 rows and the returning-arch moments through 256 rows are known. These are different observations. The larger crossing masses for the new test and the scores have not been computed yet. The new prediction does not read the earlier polymer data and uses no fitted multiplier or one-row polymer calibration. For the precise vertex, weight and port conventions see the [strip protocol](strip-protocol.md).

## Five forecasts

For a strip of height $h$, write $S_h(t)$ for the critical free spin correlation and $G_h(t)$ for the probability that a walk started at one upper port exits through a specified lower port at horizontal offset $t$. In column units the allowed offsets have the parity of $h$. The primary weight is

$$
M_h=\sum_t S_h(t)^{3/4}G_h(t)^{1/4}.
$$

For each pair $0<i<j<N$, multiply the three weights for the successive gaps $i,j-i,N-j$. Normalize over all pairs. The controls use the sum of $G_h^{5/8}$, the sum of $S_h^{5/4}$, the product of the two totals raised to the same powers as in the blend, and the bare power $h^{-1/4}$. All controls use the same three-gap rule.

The program inverts the two analytic transforms on a half-period displaced into the complex plane. It sums offsets through $64h$. The first grid length is the next power of two strictly larger than $160h$. The published values use twice that grid. A preliminary smaller grid failed the spin total check for some heights and was discarded before any new bridge calculation. At the retained settings, grid doubling changed the weights by less than $10^{-13}$ in relative terms. That is a numerical check. Score the frozen decimal entries directly, renormalizing each table to account for display rounding.

## The test

Measure the crossing masses $B_1,\ldots,B_{127}$ separately, using the strip projection formula (5.2) from [Critical honeycomb chords with prescribed boundary endpoints](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf). Check the small heights against the independent positive path transfer. The polymer law uses the same product with $B$ in place of $M$. This follows by cutting the path at the two uniquely crossed levels and summing over all possible crossing positions.

The primary score is the total variation distance at height 128. The prospective target is below **0.005**. Report the result for each of the five rules and at heights 32 and 64 too. Compare the outer-quarters event $i\le N/4,\ j\ge 3N/4$ with the measured sum. If an interval includes the threshold or the last calculation fails, report it as unresolved. The target is an empirical test, separate from an asymptotic proof.

Uniformly choosing probes first and conditioning on success gives a path with many single crossings more chances to be retained. This is different from first drawing a path and choosing two of its successful levels.
