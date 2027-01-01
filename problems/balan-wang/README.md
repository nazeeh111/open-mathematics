# How stable can real phase retrieval be?

**Open · Balan–Wang Conjecture 5.1.** Each sensor reports a magnitude. With the fewest sensors that allow unique recovery up to sign, must some pair of signals be exponentially difficult to distinguish, however the sensors are chosen?

[What would settle it](handoff.md) · [Interactive examples](https://nazeeh111.github.io/research/balan-wang/#swap) · [Papers and software](guide.md#papers-and-software) · [Reproduce the results](reproduce.md) · [Verification and credits](verification.md)

## The exact question

Take $2m-1$ real rows in dimension $m\ge2$. The longest row has length one. Full spark means every choice of $m$ rows gives an invertible matrix. The stability score is the smallest least singular value of those square blocks. Write $\Omega_m$ for the best possible score.

$$
\omega(A)=\min_{|B|=m}\sigma_{\min}(A_B),\qquad
\Omega_m=\max_A\omega(A).
$$

The question is whether $\limsup \Omega_m^{1/m}<1$.

| Setting | Result | Interpretation |
| --- | --- | --- |
| [All deterministic designs](gain.pdf) | $\Omega_m=O(m^{-2-2/55})$ | A power bound. Every fixed exponent below $2+17/464$ also works with its own constant. |
| [Two-circle construction](elliptic.pdf) | $\liminf \Omega_m^{1/m}>0.4784266948571$ | Every universal exponential base must exceed this number. The construction itself decays exponentially. |
| [Standard Gaussian entries](https://arxiv.org/abs/2609.28198) | After the same normalization the root tends to $1/4$ in probability. | This is a statement about random draws. [Other random laws and sources](status.md#which-random-results-apply) |

**Why this score matters.** For amplitude readings, the exact lower Lipschitz constant is

$$
\inf_{x\ne\pm y}
\frac{\big\|\,|Ax|-|Ay|\,\big\|_2}
     {\min(\|x-y\|_2,\|x+y\|_2)}
=\omega(A).
$$

Each coordinate uses the smaller absolute reading on $x-y$ and $x+y$. At least $m$ coordinates use the same vector, giving the lower bound. For equality choose $x-y$ to be a unit least singular direction of a minimizing block and $x+y$ a unit vector killed by the remaining rows. This argument uses magnitudes and Euclidean errors.

## Swap two sensors

**Pick one sensor first.** Take two groups of $m$ sensors that share $\lceil(m-1)/2\rceil$ members. Trade the chosen sensor, which belongs only to the first group, for a sensor belonging only to the second. Each group has a volume, the absolute determinant of its square matrix. Compare the product of those volumes before and after the swap.

[![Two seven-sensor groups trade labels 1 and 2. The other selected sensors stay in place. The product of volumes increases by a factor of more than 4,676,362.](figures/exchange.svg)](opposite.pdf)

**Why it works.** A gain multiplies every volume containing that sensor. Both products contain each sensor equally often, so the factor never changes. In [this example](orbits/unit/random-7.json) at least one group increases its volume more than 2,162 times, whatever the gains. By Cramer's rule, after scaling the largest row length to one the stability score is below $1/2162$. The example uses fixed stored data. The theorem applies to every real full-spark array at the critical count.

**What would settle the conjecture?** Call the largest such factor $W$. Allow all positive gains and let $\kappa_*$ be the best achievable worst volume ratio between neighbors differing in one row. The [exchange theorem](opposite.pdf) proves

$$
\sqrt W\le\kappa_*\le W^2.
$$

The conjecture is equivalent to showing $W\ge\exp(cm)$ for some universal $c>0$ and every sufficiently large design, even with the first sensor specified. That growth estimate remains open. [Try the swap](https://nazeeh111.github.io/research/balan-wang/#swap) · [Check the figure](figures/exchange.py) · [Optimize gains and verify the result](opposite/)

## What changes after rounding?

For seven sensors measuring a four-dimensional signal, we [redesigned a poorly conditioned array](quantized/fitted.json). Each sensor has length one. The signal lies in the unit ball. A sensor may add any error up to half a grid step to its magnitude. Clip to $[0,1]$ and round to the nearest level, taking ties upward. Use at least 146 equal intervals, for example 255 with eight bits.

| Reconstruction on the fitted design | Guaranteed worst-case error as a fraction of the **best** worst-case error on [the original](orbits/unit/random-4.json) |
| --- | --- |
| Best possible decoder | Below **24%** |
| Any unit-ball estimate compatible with the codes and error budget | Below **28%** |
| Global least-squares fit to the reported amplitudes | Below **39%** |

Distance allows either overall sign. The first row gives a reduction of more than **76%**. A separate thirteen-sensor design reduces minimax error by over 8% against the stored Fourier example, with no added error and at least 63 intervals. The [16,384-signal experiment](quantized/noise.csv) measures sample performance. A single large error affects the noisy eight-bit result. No hardware experiment was conducted.

[Read the paper](quantized.pdf) · [Fit another array](quantized/) · [Verify the inequalities](quantized/compare.py)

## A separate theorem for integer vectors

How many integer vectors in dimension $r$ can we use if every $r$ of them are independent and the largest volume is **exactly** $\Delta$? For each fixed $r\ge3$ the maximum count is bounded above and below by positive constants depending on $r$ times $\Delta^{1/(r-1)}$. This answers [Question 3.4 of Kriepke, Kyureghyan and Schymura](https://arxiv.org/pdf/2309.03772#page=12). Our [construction](integral/) attains every sufficiently large integer height and includes a volume of one. A separate check of [74 vectors in dimension six](integral/records/r6-h10000000000002027.json) found all **185,250,786** blocks nonsingular.

For a critical integer design, the [paper](integral.pdf) also proves exponential growth of the largest absolute determinant after dividing by the greatest common divisor of all determinants. A large determinant alone gives no guarantee of an exponentially large change in one swap.

## A certificate for 47 sensors

In [dimension 24](dispersion/large/mod-24.json) there are **16,123,801,841,550** square blocks. At every positive gain setting one of two fixed blocks has volume below **1/79,000** of the root mean square of all those volumes.

[![Two 24-row groups share sensor 24. A separate pair of signals disagrees at sensor 17 only.](figures/two.svg)](pairs.pdf)

A separate [pair of signals](pairs/witness/mod-24-1-omega.json) gives unit-row reading distance below 1/5,700,000 of signal distance. [Compare 22 and 23 bits](https://nazeeh111.github.io/research/balan-wang/#two-blocks) · [Verify the three claims](guide.md#a-certificate-for-47-sensors)

## Papers and software

The [technical guide](guide.md) collects the [paper index](guide.md#papers-and-software), LaTeX sources, packages and programs. Start with the [deterministic bound](gain.pdf), the [swap theorem](opposite.pdf) or the [tight-frame reduction](tilt.pdf).

The manuscripts are unrefereed. [Lean checks and independent internal reviews](verification.md) cover the stated parts of the work. [The handoff](handoff.md) separates the open real question from the integer result and explains why the final approach stopped.
