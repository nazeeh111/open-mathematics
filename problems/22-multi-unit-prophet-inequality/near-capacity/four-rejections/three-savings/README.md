# Three-selection Poisson additive regret below 0.239

Consider a marked Poisson process of arbitrary finite intensity on a time interval of length one, with iid rewards in \([0,1]\). The expected top-three reward exceeds the optimal adapted reward with three slots by less than \(239/1000\), uniformly over the intensity and reward law.

## A universal policy

Use eight time intervals of length \(1/8\). Transform the marks into upper quantile intensities: the intensity coordinate is uniform from zero to the total intensity, and better rewards have smaller coordinates. Randomize within reward atoms. With \(j\) slots left, select if this coordinate is at most the rate for \(j\) in the current phase.

| Phase | One slot | Two slots | Three slots |
| ---: | ---: | ---: | ---: |
| 1 | 1.599 | 1.888 | 2.934 |
| 2 | 1.630 | 2.188 | 3.638 |
| 3 | 1.683 | 2.383 | 3.988 |
| 4 | 1.794 | 3.305 | 5.118 |
| 5 | 2.018 | 4.308 | 5.871 |
| 6 | 2.600 | 5.503 | 6.511 |
| 7 | 4.716 | 6.202 | 8.552 |
| 8 | 7.310 | 9.681 | 12.932 |

All rates are below 13. Ignore points with intensity coordinate above 13. If the true intensity is below 13, simulate independent zero-reward points on the missing coordinate range. A virtual selection of such a point consumes a virtual slot. The real selections still respect the quota.

For a layer of positive reward height, write \(z\) for its intensity and \(e_{\ell,j}\) for the expected time spent with \(j\) slots in phase \(\ell\). If \(r_{\ell,j}\) denotes the displayed rate, the expected number selected in that layer is
\[
 A(z)=\sum_{\ell,j}e_{\ell,j}\min(z,r_{\ell,j}).
\]
Indeed, conditional on the current state, eligible layer points arrive at rate \(\min(z,r_{\ell,j})\). The prophet's expected capped count is
\[
 B(z)=3-(3+2z+z^2/2)e^{-z}.
\]

## Rational certificate

Uniformize with proposal rate 13 and hence with mean \(13/8\) proposals per phase. When the current state has \(j\) slots, the proposal moves it to \(j-1\) with probability \(r_{\ell,j}/13\). For a fixed count of proposals, the state probabilities before each proposal are computed by a finite Markov recursion. Summing those probabilities over the proposal positions, averaging over the count, and dividing by 13 yields the time exposures by the Poisson compensation identity.

The verifier truncates the count at 22 and replaces \(e^{-13/8}\) by its degree-25 Taylor lower bound. Nonnegative transitions preserve lower bounds when discarded probability and fixed-point rounding reduce the state masses and exposures. The resulting coverage lower bound is concave and piecewise affine. At each point of the \(1/50\)-spaced intensity grid from zero to 13, a degree-55 Taylor lower bound on \(e^{-z}\) gives a rational upper bound on \(B(z)\). The exact inequality \(\lvert B''(z)\rvert=z^2e^{-z}/2\le1\) bounds the error above the chord by \((1/50)^2/8\). Since the lower coverage lies above its chord, checking the resulting grid deficits plus this error covers the whole interval. At \(z\ge13\), all virtual rate thresholds have saturated and the prophet count is at most three. The replay verifies a uniform deficit at most \(0.238871\). Integration over the unit reward-height range proves the additive bound.

Replay in this directory with

    python3 verify.py

The replay uses only exact rational arithmetic.

## Transfer to bounded finite laws

Let \(\beta_{n,3}\) denote the worst additive regret for \(n\) iid draws in \([0,1]\). For the same reward law, let the Poisson intensity be \(n\). Revealing the total count \(L\) can only help its online player, and conditional on that count the optimal reward is the ordinary horizon-\(L\) reward. The finite Bellman value is concave in the horizon by [slot interlacing](../../../thinning.md), so this revealed-count upper bound is at most the online value at \(n\) draws.

At a layer \(q\), couple a Poisson variable of mean \(q\) to a Bernoulli variable of mean \(q\) by making the Bernoulli equal to one whenever the Poisson variable is positive, and supplying the missing success probability when the Poisson variable is zero. The expected absolute difference is \(2(q-1+e^{-q})\le q^2\). Couple the \(n\) pairs independently and apply the 1-Lipschitz capped count. For \(z=nq\le A\), the finite prophet count is at most \(A^2/n\) above the Poisson count. For \(z>A\), their difference is at most \(3-B(A)\), since the finite count is at most three. Thus for every \(A>0\),
\[
 \beta_{n,3}<\frac{239}{1000}+
 \max\!\left\{\frac{A^2}{n},(3+2A+A^2/2)e^{-A}\right\}.
\]
