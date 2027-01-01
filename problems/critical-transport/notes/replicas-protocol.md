# When four polymers meet a horizontal level

Use independent copies of the regular free-end bridge in an infinite strip, each of height $N$. The paths may overlap. A common separator is an interior level crossed exactly once by **every** path. They need not use the same horizontal position. All one-bridge masses through 128 are known. We are predicting a new statistic of these already measured inputs before computing it. This is an analytic test of a derived observable, not a new independent source of polymer data.

The single-bridge intensity of a separator at $i$ is $B_i B_{N-i}/B_N$. For $r$ copies the renewal mass is $B_j^r$. Our proposed scaling law changes character at **four**. With one, two or three copies a macroscopic fractal set of common levels is left. With four, the count should grow like the logarithm of the height, while the fraction of trials with any common level in the middle half goes to zero. With five or more the total count should stay tight.

Write $b=0.96253140364587\ldots$ for the crossing amplitude in the [inclination protocol](angle-mass-protocol.md), and $a=b^4$. For four copies our predictions are

- The mean number of common levels in the middle half approaches $2a\log 3$.
- The mean total number of interior common levels increases by $2a\log 2$ on doubling from 64 to 128.
- The chance of at least one common level in the middle half is asymptotic to $2\log 3/\log N$.
- Given at least one common level there, their mean number is asymptotic to $a\log N$.

For the numerical check take the middle half **inclusive**, $N/4\le i\le 3N/4$. Score all four at 128 rows. Use relative tolerances of 5% for the two unconditional means and 25% for each of the two slower logarithmic comparisons. Use measured divided by predicted minus one. Score unresolved enclosures as unresolved. These tolerances are heuristic. The conditional mean is linked to the preceding probability, and the comparisons share their input data.

Record the same observables at 16, 32 and 64 rows and for 1 through 9 copies. Invert a positive renewal decomposition or a first-hit equation, check its normalization against the separate one-point sum, and keep rounding uncertainty separate from finite-height error. No fitting of an additive logarithmic constant is permitted for the predictions.
