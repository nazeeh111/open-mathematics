# Stability of real phase retrieval at the minimum measurement count

**Open.** Can cleverly chosen sensors avoid exponential loss of stability as the signal dimension grows?

Each sensor reports a magnitude. In dimension $m$, the fewest real sensors that can determine every signal up to sign is $2m-1$. Even when recovery is unique, two very different signals can produce almost the same readings. The conjecture asks whether the worst sensitivity to noise must grow exponentially, however we choose the sensors.

[The question](#the-exact-question) · [Papers and software](#papers-and-software) · [Try seven gains](https://nazeeh111.github.io/research/balan-wang/#gain-list) · [Find weak blocks](https://nazeeh111.github.io/research/balan-wang/#neighbors) · [Check the evidence](verification.md)

## A certificate for 47 sensors

**Two blocks out of 16 trillion.** Take [47 sensor directions](dispersion/large/mod-24.json) in dimension 24. Each group of 24 sensors forms a square block. Its volume is the absolute value of its determinant. The two blocks below share sensor 24. Choose any positive gains. At least one of the two has volume below **1/79,000** of the root mean square across all 16,123,801,841,550 blocks at those gains. Which one is smaller can change.

[![Two selections share sensor 24. In a separate test, two signals produce the same magnitudes at every unit sensor except number 17.](figures/two.svg)](pairs.pdf)

**Why two?** For every sufficiently large critical array of full column rank, the [two-block theorem](pairs.pdf) gives two choices with a bound of $\exp(-c\sqrt m)$ times the root mean square. Pick their shared sensor in advance. For full spark one fixed block can never suffice. Turn up just its gains and its volume will dominate the average.

**What if each sensor has 22 bits?** Two signals more than 1.3617 apart in the unit ball yield the same 47 rounded magnitudes on this array. Any decoder returning one answer must miss at least one by more than **0.68085**. The calculation uses a uniform grid on $[0,1]$ and no additional noise. [Try 22 or 23 bits](https://nazeeh111.github.io/research/balan-wang/#two-blocks) · [Derive the signals](rounding.md) · [Check every reading](figures/rounding.py)

**What this says about stability.** Volume measures a product of singular values. Stability depends on the smallest one. We use a separate pair of blocks and exchange sensors 42 and 17 to obtain the second bound below. Labels here start at one. In the files they start at zero.

| Check on the 47-sensor array | Guaranteed upper bound |
| --- | --- |
| [Two selected volumes](pairs/records/mod-24-23-volume.json), any positive gains | Smaller volume divided by the root mean square is below **1/79,000**. |
| [A single swap](pairs/records/mod-24-1-omega.json), any positive gains and any invertible right transformation | The stability score divided by the largest row length is below **1/29,500**. |
| [Two explicit signals](pairs/witness/mod-24-1-omega.json), all rows of length one | Readings agree at 46 sensors. Their distance is below **1/5,700,000** of the signal distance up to sign. |

Run the three checks from this directory with the Python 3.11+ standard library.

~~~sh
python3 -B -O pairs/certificate.py dispersion/large/mod-24.json pairs/records/mod-24-23-volume.json --volume-below 1/79000
python3 -B -O pairs/certificate.py dispersion/large/mod-24.json pairs/records/mod-24-1-omega.json --omega-below 1/29500
python3 -B -O pairs/signals.py dispersion/large/mod-24.json pairs/witness/mod-24-1-omega.json --check
~~~

[Search your own array](pairs/) · [Independent calculation](pairs/dualcheck.py) · [All 23 results](pairs/results.csv) · [Figure source](figures/two.py)

The [earlier 47-block list](figures/blocks.svg) guarantees **1/4096** on the same array. Its [independent certificate](dispersion/large/list-24.json) proves a saving of at least 24.386604593 bits in squared volume. The [counting theorem](dispersion.pdf) also estimates how many small blocks must exist. [Check the list](dispersion/) · [Generate the grid](figures/blocks.py)

**Try the smaller example.** [Change the gains on seven sensors](https://nazeeh111.github.io/research/balan-wang/#gain-list) or open [the standalone HTML](figures/gains.html) in a local checkout. Double sensor 1. The volume of sensors 3, 4, 5 and 6 drops below 4.43% of the new root mean square. [Check the demonstration](figures/check_gains.py)

## Which gains should a designer choose?

For a [seven-sensor array](orbits/unit/random-4.json), compare a choice maximizing the worst block volume after column orthonormalization with a choice favoring stability. Give both arrays maximum row length one. The answer depends on the noise.

| Model | Result for this array |
| --- | --- |
| Bounded amplitude errors of Euclidean norm at most $\eta$, $0<\eta\le10^{-3}$, signal norm at least one | Stability-oriented gains reduce worst-case minimax error by more than **13.30%** relative to the volume choice. |
| Uniform unit signal, independent Gaussian amplitude errors, readings clipped at zero, global amplitude least squares | Volume-oriented gains have smaller expected squared error by more than $0.45\sigma^2$ for $0<\sigma\le10^{-12}$. |

These are mathematical comparisons under the stated assumptions. The [paired simulations](tilt/noise.csv) use larger noise levels and synthetic readings. [Read the proof](tilt.pdf) · [Optimize gains](tilt/) · [Verify the example](tilt/performance.py)

## What is proved so far

- The [unrestricted bound](gain.pdf) gives $\omega(A)\le C m^{-2-2/55}$ for every real design with row lengths at most one. For Euclidean errors any fixed power below $2+17/464$ works. The exponential question remains open.
- The [tight-frame reduction](tilt.pdf) associates to every admissible $A$ a design $T$ with unit rows and $T^\top T=((2m-1)/m)I$. It satisfies $\omega(T)\ge\omega(A)^2/\sqrt m$. Exponential decay on this smaller family would settle the general problem.

- The [design software](gain/) chooses weights for fixed sensor directions. A separate verifier checks the best attainable guarantee in Parseval form. [Figure 6](gain.pdf#page=26) shows why different error budgets can favor different weights.
- [Figure 1](gain.pdf#page=2) shows why the weakest square block controls phase retrieval. [Figure 4](gain.pdf#page=18) explains why the proof uses several widths. [Figure 5](gain.pdf#page=24) shows how the other singular values of a block can tell a different story. The [plot data](gain/spectra.csv) cover all 35 choices of four rows from the seven-sensor example.
- [Finding weak row sets](spread.pdf) shows how to search just $m+1$ blocks after a random start. This works for any fixed full-spark design. The [software](spread/) gives a pair of signals that certifies the weakness it finds. A separate deterministic search proves that two square blocks have very different volumes.
- [Choosing one sensor](completion.pdf) gives two equivalent geometric forms of the unrestricted question. With six sensors fixed, we can prove that a particular seventh sensor gives the best possible separation. We also prove an improvement in mean squared error for a specified range of noise.
- [Unsigned minors and stability](unsigned.pdf) gives an equivalent test for a counterexample using only positive numbers. For seven sensors in dimension four, it also proves that the best separation and the smallest average error can favor different designs.
- The [symmetry bound](symmetry.pdf) covers arrays with many ways to permute their sensor lines by an invertible map. For seven values of $m$, [explicit arrays](symmetry/) outperform every competitor with more such permutations than sensors.
- The [Paley result](lines.pdf) identifies precisely when this highly symmetric construction loses information after one deletion. In an example with 126 sensors in 63 dimensions, the sensors split into two halves each missing six signal directions. Even ten additional sensors cannot guarantee recovery for that array.
- The [design method](orbits.pdf) certifies how much a chosen set of directions can improve under one shared coordinate change and individual row normalization. A better worst-case guarantee can coexist with worse average reconstruction in noise.

[Replace a sensor](completion/) · [Recover a design from rounded volumes](unsigned/) · [Use the seven arrays](symmetry/) · [Try the optimizer](orbits/) · [Check the Paley examples](lines/) · [Reproduce the calculations](reproduce.md) · [Proof coverage](verification.md)

## The exact question

For a real matrix with $n=2m-1$ rows, $m\ge2$ columns and maximum Euclidean row length one, put

$$
\omega(A)=\min_{|B|=m}\sigma_{\min}(A_B),\qquad
\Omega_m=\max_A\omega(A).
$$

Full spark means every $m$-row block is invertible. The maximum exists by compactness. A singular block gives score zero and normalizing short nonzero rows to unit length can only increase the score. Balan and Wang ask whether $\limsup_m\Omega_m^{1/m}<1$.

The [unrestricted power bound](gain.pdf) and [two-circle construction](elliptic.pdf) give

$$
 \Omega_m=O(m^{-2-2/55}), \qquad
 \liminf_{m\to\infty}\Omega_m^{1/m}\ \ge\ \beta_{\rm grid}>0.4784266948571 .
$$

The lower examples exist in every dimension and can be chosen exactly tight. They decay exponentially. A disproof would need a subexponential family along an unbounded sequence of dimensions. The [status and research record](status.md) gives the remaining determinant inequality, the source checks and the distinction from probabilistic results.

For signals $x,y$ use the smaller of $\|x-y\|_2$ and $\|x+y\|_2$ as their distance, since an overall sign cannot be observed. The smallest ratio of output distance to this signal distance, over pairs distinct up to sign, is exactly $\omega(A)$ at the critical count. Smaller scores mean greater worst-case sensitivity. These statements are for the amplitude $|Ax|$, with the bound on the longest row fixed.

## Can a short test find the weak spot?

Suppose seven sensors measure a four-dimensional signal. To look for a weak set of four sensors, keep two, then draw the five remaining directions in the plane perpendicular to the first two. A line and its reverse represent the same sensor. Order the lines around a half-circle and test each pair of neighbors, including the last and first. Five tests suffice to find the weakest completion of the starting pair.

[Try the example](https://nazeeh111.github.io/research/balan-wang/#neighbors) or [check the certificates](spread/). The webpage numbers sensors starting at one. The programs start at zero.

The general search begins with $m-2$ uniformly chosen rows. The root mean square of the certified upper bound on $\omega$ is at most $C/m^2$ for **every** fixed full-spark array with row lengths at most one. [Figure 4](spread.pdf#page=20) shows what happens if we ask for a stronger result, within twice the true minimum. On one optimized design in dimension seven every starting set succeeds. On one random design only 21 of 1,287 succeed.

A list fixed before seeing the rows behaves differently. [Section 7](spread.pdf) constructs full-spark designs that protect every specified block. In the [nine-dimensional example](spread/examples/) all 17 consecutive blocks, including those that wrap around, score above $0.0382805187$. One omitted block scores at most $0.0000029695$. A test of the listed blocks alone would overestimate the guarantee by a factor greater than 12,891.

## Can one replacement help?

Suppose each sensor measures the magnitude of the projection onto its direction. Six directions in four dimensions are fixed. We can choose the seventh. Any set of four that omits this sensor puts a ceiling on what a replacement can achieve.

| Choice of seventh sensor | Separation on new blocks | Separation on all blocks | Small-noise error coefficient |
| --- | ---: | ---: | ---: |
| Original | 0.01678 | 0.01678 | 0.70748 |
| Best on new blocks | 0.11288 | 0.05872 | 1.12408 |
| Joint choice | 0.05872 | 0.05872 | 0.64998 |

A larger separation protects against worst-case errors. A smaller coefficient improves average error at small noise. [Figure 1](completion.pdf#page=2) shows why the two replacements tie on the full score. The joint choice minimizes the coefficient among all directions that attain the ceiling.

For the rounded joint choice the reduction in the leading coefficient is **8.13%** relative to the original. For a uniform unit signal in four dimensions with independent Gaussian amplitude errors of standard deviation $\sigma/2$, clipping at zero and global least squares, the reduction in expected squared error exceeds $0.015\sigma^2$ whenever $0<\sigma\le0.005$. The [pointing calculation](completion.pdf#page=16) asks a different question. It gives the largest allowed error in aiming the new sensor while preserving the optimal separation and keeping the leading error coefficient at most $2/3$. No hardware was tested.

The [directions, code and certificates](completion/) cover fifteen replacement problems in dimensions three through six. Each proof checks every potential direction by grouping cases according to determinant signs. The six fixed directions above come from a rounded Gaussian sample. The [seven-row global design](seven.pdf) also allows those six to move.

## Can local tests settle the question?

A square block of rows spans a parallelepiped. Its volume is the absolute determinant. Let $K_{\rm vol}$ be the largest ratio of two volumes when we replace just one row. The conjecture is equivalent to exponential growth of the smallest achievable $K_{\rm vol}$.

The [new criterion](unsigned.pdf) starts with positive numbers in place of volumes. For any fixed $m-2$ rows, take four further labels. Split them into two pairs in each of the three possible ways, append each pair to the fixed rows and multiply the two assigned numbers. For actual volumes the largest product equals the sum of the other two.

Let $\delta$ be the worst error in this equality divided by the largest product. If $100m^3K_{\rm vol}^2\delta\le1$, the [reconstruction algorithm](unsigned/) produces a real array with score at least $1/(4mK_{\rm vol})$ at the critical count. A disproof is therefore equivalent to finding such tables with $\log K_{\rm vol}=o(m)$ along an unbounded sequence. The same set must have one value however it is reached. A strategy achieving small ratios along each separate order fails exactly this requirement.

## Which seven sensors are better?

The answer depends on what we want to protect. The [seven-sensor comparison](unsigned.pdf) uses four signal coordinates and maximum row norm one. A larger $\omega$ separates difficult signal pairs better. A smaller $J$ means less average squared error to leading order when noise is small.

| Design | Largest volume ratio $K_{\rm vol}$ for a one-row change | Separation $\omega$ | Leading error $J$ |
| --- | ---: | ---: | ---: |
| Smallest $K_{\rm vol}$, then best separation | 3.020482 | 0.174766 | 0.599506 |
| Best separation | 3.202694 | **0.184525** | 0.583228 |
| Harmonic | 4.048917 | 0.148053 | **0.571429** |

**A proved comparison at positive noise.** For a uniform unit signal and independent Gaussian amplitude errors of standard deviation $\sigma/2$, clip negative readings to zero and fit by global least squares. For $0<\sigma\le0.0006$, the harmonic design has the smallest expected squared error of these three, followed by the best-separation design. Both gaps exceed $0.001\sigma^2$. The ranking is restricted to this model. The [paired experiment](unsigned/comparison.csv) uses 65,536 draws and one extra random array. It provides no hardware guarantee.

## When symmetry costs stability

A projective symmetry is a permutation of sensor lines induced by a single invertible map. Suppose there are more of these symmetries than sensors. In that case the [symmetry theorem](symmetry.pdf) gives

$$
 \omega(A)\le (m+1)\exp\!\left(-\pi\sqrt{(m-1)/24}\right).
$$

The exponent grows like a square root. The conjecture asks for linear growth in the exponent for every array. The proof finds a weak group of sensors by taking equal steps around a cyclic ordering. In the prime Paley examples these particular groups alone cannot show exponential loss. Other groups of rows still matter.

[Seven arrays and their certificates](symmetry/) give a strict improvement over the entire symmetry class at $m=11,12,13,14,16,17,18$. For example, in dimension 14 the best symmetric score is below $0.000003982$, while the new array scores at least $0.000022675$.

At $m=11$ through $14$ these arrays also more than halve the limiting mean squared error coefficient compared with **every** member of that class within 0.1% of its optimum. This concerns global least squares with clipped Gaussian amplitude noise. For each pair there is also a finite-noise guarantee on at least 98% of unit signals for noise standard deviation at most $10^{-11}/\sqrt m$ per sensor. That range is very small. The result and the simulation below answer different questions.

## A comparison in noise

In one fixed seven-dimensional example with 13 rows, Gaussian noise with standard deviation $0.05/\sqrt7$ per sensor was added to each amplitude before clipping negative values to zero. The table summarizes 32,768 fresh paired trials using least squares. All designs use the same signals and noise in each trial.

| Design | Worst score, higher is better | RMS error, lower is better |
| --- | ---: | ---: |
| Starting directions | 0.00001708 | 0.0501 |
| Optimized for worst score | 0.00010170 | 0.1513 |
| Optimized with a lower energy bound | 0.00006361 | 0.0436 |
| Balanced to distribute energy equally | 0.00002397 | 0.0417 |

Here the extra energy constraint requires each unit signal to produce at least 90% of the energy it would have under exact balancing. It keeps typical error low while retaining more than twice the balanced array's worst score. The first three scores have exact integer certificates. The balanced estimate and all errors are numerical. The [paired results](orbits/comparison.csv) include standard errors, and the [paper](orbits.pdf#page=16) gives the separate small-noise guarantee. These trials describe this simulation only.

## Papers and software

| Preprint | Result | Files |
| --- | --- | --- |
| [Two fixed row sets certify small volume under all sensor gains](pairs.pdf) | Two fixed choices at the critical count, short lists at other proportions and a separate stability test. | [LaTeX](pairs.tex) · [Archive](pairs-arxiv.tar.gz) · [Software](pairs/) |
| [Small maximal minors under arbitrary row scalings](dispersion.pdf) | A short list for all gains and a count of small blocks. | [LaTeX](dispersion.tex) · [Archive](dispersion-arxiv.tar.gz) · [Software](dispersion/) |
| [Two determinant criteria for real phase retrieval](tilt.pdf) | A reduction to tight arrays, sharp gain comparisons and a noise trade-off. | [LaTeX](tilt.tex) · [Archive](tilt-arxiv.tar.gz) · [Software](tilt/) |
| [Finding weak row sets and unequal determinants in real frames](spread.pdf) | Circular search, a deterministic volume gap and designs for prescribed blocks. | [LaTeX](spread.tex) · [Archive](spread-arxiv.tar.gz) · [Software](spread/) |
| [Choosing one sensor for stable real phase retrieval](completion.pdf) | Geometry of the unrestricted question, optimal replacement, pointing tolerance and a positive-noise comparison. | [LaTeX](completion.tex) · [Archive](completion-arxiv.tar.gz) · [Software](completion/) |
| [A power improvement in deterministic instability at the real phase retrieval threshold](gain.pdf) | A bound for every data norm from the sum to the maximum, a spectral test for the conjecture, optimal weights for a sum budget and recovery with outliers. | [LaTeX](gain.tex) · [Archive](gain-arxiv.tar.gz) · [Software](gain/) |
| [Unsigned minors and stability in real phase retrieval](unsigned.pdf) | Recovery from rounded volume data. Equivalent criteria in growing dimension. Exact seven-row determinant ratios, sensitivity of the optimum and a finite-noise comparison. | [LaTeX](unsigned.tex) · [Archive](unsigned-arxiv.tar.gz) · [Programs and data](unsigned/) |
| [Stability limits for symmetric real phase retrieval](symmetry.pdf) | Classification of arrays with more projective symmetries than sensors, bounds from equally spaced rows, limits under low-rank changes, and finite comparisons for worst cases and average error. | [LaTeX](symmetry.tex) · [Archive](symmetry-arxiv.tar.gz) · [Arrays and checks](symmetry/) |
| [Optimizing real phase retrieval within a projective class](orbits.pdf) | A unique optimal metric, checkable upper and lower bounds, a sharp threshold for a lower energy constraint, a spectral comparison and exact optima within five Paley classes. | [LaTeX](orbits.tex) · [Archive](orbits-arxiv.tar.gz) · [Optimizer and data](orbits/) |
| [Rank loss in real Paley measurements over nonprime fields](lines.pdf) | After one deletion, a real Paley conference array does phase retrieval exactly when the field order is prime. The paper quantifies how many signal directions can be lost. | [LaTeX](lines.tex) · [Archive](lines-arxiv.tar.gz) · [Examples and checks](lines/) |
| [An inverse-square bound for real phase retrieval at the injectivity threshold](paper.pdf) | Every deterministic design obeys the polynomial upper bound. A planar strip construction disproves the separate fixed-surplus conjecture at three extra rows. | [LaTeX](paper.tex) · [Source archive](paper-arxiv.tar.gz) |
| [Real phase retrieval on the two circles of an elliptic curve](elliptic.pdf) | Optimized limiting base for two equally spaced grids with variable populations. Explicit rational parameters reach the certified interval even under exact tightness. | [LaTeX](elliptic.tex) · [Archive](elliptic-arxiv.tar.gz) · [Programs](elliptic/) |
| [Worst Fourier row sets and optimal stability on the positive Grassmannian](positive.pdf) | Sharp asymptotics with leading constants on the positive sign class. Exact unrestricted solution for two extra rows, including $m=3,n=5$. | [LaTeX](positive.tex) · [Archive](positive-arxiv.tar.gz) |
| [Small singular values on the nonnegative Grassmannian and stability under changes of rank](spectrum.pdf) | Sharp exponent after perturbations of sublinear rank. An obstruction to all the degree-$m$ two-circle evaluations considered there, allowing arbitrary positions. | [LaTeX](spectrum.tex) · [Archive](spectrum-arxiv.tar.gz) |
| [Exponential concentration in nonnegative subspaces](concentration.pdf) | A positive fraction of a nonnegative plane concentrates on an arbitrarily small fixed fraction of the coordinates. Even a nonnegative subspace of dimension proportional to $m$ suffices for exponential instability. | [LaTeX](concentration.tex) · [Archive](concentration-arxiv.tar.gz) |
| [The optimal seven real measurements for phase retrieval in dimension four](seven.pdf) | An isolated algebraic optimizer, unique up to signed row permutations and orthogonal changes of variables. Proof data cover all 11 sign classes. | [LaTeX](seven.tex) · [Archive](seven-arxiv.tar.gz) · [Checker](four/) |
| [Row exchanges, worst Fourier blocks and optimal positive measurement arrays](exchange.pdf) | The sign test for any symmetric data norm, a universal $O(m^{-5/2})$ bound for the maximum norm and restrictions on every block spectrum. Exact worst Fourier sets at every size. | [LaTeX](exchange.tex) · [Archive](exchange-arxiv.tar.gz) · [Weights](exchange/) |
| [Recovery and optimal design with bounded errors in each real phase retrieval measurement](radius.pdf) | Sharp small-noise error and a threshold change in dimension five. A unique optimal seven-row array for the maximum norm. | [LaTeX](radius.tex) · [Archive](radius-arxiv.tar.gz) · [Certificates and decoder](radius/) |
| [Gaussian perturbations of deterministic measurement arrays at the phase retrieval threshold](smoothing.pdf) | Exponential rate and counts under vanishing measurement perturbations. Every bounded deterministic center is allowed. | [LaTeX](smoothing.tex) · [Archive](smoothing-arxiv.tar.gz) · [Calibration experiment](calibration/) |
| [Crowding in projections of real measurement arrays](crowding.pdf) | Earlier necessary conditions for the now excluded inverse-square order. They concern projected directions, the effect of a deletion, independent samples and strict moment inequalities for reciprocal volumes. | [LaTeX](crowding.tex) · [Archive](crowding-arxiv.tar.gz) · [Exact geometric tests](crowding/) |
| [Reciprocal volumes of random row sets and the effect of a sparse column shift](volumes.pdf) | A family that passes the strict volume inequalities but has exponential base $1/4$. The uniform test over restrictions detects this example. | [LaTeX](volumes.tex) · [Archive](volumes-arxiv.tar.gz) · [Restriction search](volumes/) |
| [Affine interpolation in thin slabs and a test for real measurement arrays](incidence.pdf) | A conditional $o(m^{-2})$ bound from projections to five dimensions. Quantitative hypotheses give a power gain. | [LaTeX](incidence.tex) · [Archive](incidence-arxiv.tar.gz) |
| [Erasing rows near the square threshold](near.pdf) | Deterministic upper bounds one and two measurements above criticality. Exact optimum for six real measurements in dimension three. Fluctuation bounds under volume sampling. | [LaTeX](near.tex) · [Archive](near-arxiv.tar.gz) |
| [Optimal distortion and least-squares stability for seven real measurements](criteria.pdf) | Sharp optima for three further criteria. One gives the best condition number and a boundary point of the locally positive semidefinite problem. | [LaTeX](criteria.tex) · [Archive](criteria-arxiv.tar.gz) · [Certificates](criteria/) |
| [Certified frame design and small-noise risk in real phase retrieval](designs.pdf) | Exactly tight designs beat every cyclic column space at $m=4,5,6,8,10$. The risk expansion distinguishes average reconstruction error from the worst-case guarantee. | [LaTeX](designs.tex) · [Archive](designs-arxiv.tar.gz) · [Programs](design/) |
| [Sharp error bounds for recovery up to sign with unknown noise](recovery.pdf) | A noise-independent decoder attains the small-noise minimax error. An exact spectral formula gives the worst amplification of clipped global least squares. | [LaTeX](recovery.tex) · [Archive](recovery-arxiv.tar.gz) · [Decoder](decoder/) |

These are unrefereed results. The [verification record](verification.md) gives the scope of the proofs and checks, including contributions. The [reproduction guide](reproduce.md) covers the optimizers, integer and interval checkers, simulations, Lean build and extracted-source PDF builds. [Lean 4](lean/) checks the unrestricted inverse-square order, the equality of the amplitude and block bounds for Euclidean and maximum norms, the row deletion and complementary sampling identities, preservation of a lower bound under a specified signal lift, the Euclidean and cube exchange sign rules and the uniform Euclidean recovery and minimax inequalities.

The [unsigned-minor Lean file](unsigned/Unsigned.lean) verifies scalar and sign steps in the recovery proof. The full construction and finite-noise comparison are written proofs with exact supporting calculations.

The [additional Lean file](symmetry/HarmonicCertificates.lean) proves the implications used to certify upper bounds with a mixture of test vectors and to cancel row scalings in translated interpolation formulas. The symmetry and Fourier arguments are in the paper.

The [proof of the weight certificate](gain/Weights.lean) shows how one witness per sensor bounds every positive rescaling. [Angular.lean](gain/Angular.lean) and [MixedWidths.lean](gain/MixedWidths.lean) check selected moment, angular and spectral inequalities. The full asymptotic proof is in the paper.

## Deterministic bounds

The [main theorem](gain.pdf) covers every real array, with the longest row of length one. Write $\tau_q$ for the lower separation constant when errors in the readings use the $\ell_q$ norm. In particular
$$
 \tau_1\le C m^{-3/2-2/43},\qquad \omega=\tau_2\le C m^{-2-2/55},\qquad
 \tau_\infty\le C m^{-5/2-2/79}.
$$
Here $C$ is absolute. For $x=1-1/q$ the general exponent is $3/2+x+1/\max(43/2+12x,31/2+24x)$. At $q=1,2,\infty$ any fixed gains strictly below $4/85,17/464,3/118$, respectively, are possible with gain-dependent constants. The [certificate programs](gain/) give numerical error bounds for specified arrays.

**How the proof works.** Project the rows into three dimensions. Two nearly parallel rows determine a plane. Look at rows close to the plane and count how many respond strongly along a direction inside it. In a narrow band no such row responds. In a wider band many do. Somewhere between the two widths there must be a large change in the count per unit width.

The [sampling diagram](gain.pdf#page=15) shows how to compare these counts while varying how many coordinates are free. Each step uses a different moment. [Figure 4](gain.pdf#page=18) shows how this improves the power. To control nearly dependent rows, the argument uses a [symmetric sum over angles](gain.pdf#page=7) and a comparison with the complementary measurement space. The [change of power mean](gain.pdf#page=8) reduces the influence of unusually large determinants without changing the probability on square blocks.

**Other row counts.** For $n>m$ put $d=\min(m,n-m)$. Write $\|A\|_F/\sqrt n$ for the root mean square row length. In particular
$$
 \omega(A)\le C\frac{\|A\|_F}{\sqrt n}\,m^{-1/2}d^{-3/2-2/55}.
$$

**Omitted readings.** The [extrapolation bound](gain.pdf#page=3) applies to every full-spark array with $m$ columns and $m+b$ rows, where $m,b\ge2$, without a row-length hypothesis. A signal exists whose readings on some basis $B$ are signs and whose remaining readings satisfy
$$
 \sum_{j\notin B}|(Ax)_j|\ge c\,m b\max(m,b,\min(m,b)^{1+2/79}).
$$
Taking one nonzero input reading instead gives the [single-label bound](gain.pdf#page=3). Some absolute ratio of adjacent maximal minors is at least $c\max(m,b,\min(m,b)^{1+2/43})$.

**The whole spectrum.** At the critical count every square block, with singular values in increasing order, satisfies $\sigma_j(A_B)\ge c\,j^{2+2/55}\omega(A)$. [Section 10](gain.pdf#page=20) transfers any universal estimate in smaller dimensions to an inequality for these singular values. [Section 12](gain.pdf#page=29) asks how fast they must grow in a matrix whose square submatrices of every size have least singular value at least one. In that class the sum of the reciprocal square roots is uniformly bounded. Exponential growth would require control of the sums with powers tending to zero.

## How does a bad reading affect recovery?

With a small budget $\epsilon$ on the sum of absolute amplitude errors, a signal of length at least one has sharp worst-case recovery error $\epsilon/\tau_1$. Even a single changed reading forces this risk. The [decoder and threshold](gain.pdf#page=25) use a nearest fit followed by inversion on the largest readings.

A different guarantee applies to almost every signal. With $2m-1$ full-spark measurements, $k$ arbitrary outliers and no other noise, the sharp condition for exact recovery of almost every signal is $2k\le m-2$. The [observable margin](gain.pdf#page=27) gives a sufficient test when there is background noise. [Run the rational decoder](gain/sum_decode.py) or see the [instructions](gain/).

In a [paired simulation](gain.pdf#page=28) on one optimized seven-row example, the median distance up to sign was 0.161983 for least squares and 0.000743 for a fit ignoring one residual. One sensor received an extra 0.25 on top of a total absolute error budget of 0.002. Without that impulse least squares had the smaller median. The [108 records](gain/noise.csv) are synthetic. They establish no performance claim for a physical sensor.

### Earlier estimates and tests

For $n\ge m+1$ put $N=n-m+2$ and $\tau(A)=\min_{|B|=m}\sigma_{\min}(A_B)$. The [angular proof](paper.pdf) gives the explicit bound

$$
 \tau(A)^2\le
 \frac{2\pi^2\big(1+(1+\pi\sqrt{2})^2\big)\operatorname{tr}(A^\top A)}
 {N(N-2)^2 m(m-1)} .
$$

A weighted maximal inequality bounds the sum of squared inverse coordinates even when their worst extensions are different. Row volumes cancel the lengths lost in projection. The Lean proof uses two real coordinate charts and obtains the same order with a larger constant.

The [exchange theorem](exchange.pdf) gives the earlier quadratic estimate on the spectrum. The [crowding argument](crowding.pdf) developed tests under the hypothesis $A^\top A=I$ and $\omega(A)\ge c/m^2$ along a sequence of growing dimensions. That hypothesis is now ruled out. The tests explain what led to the new argument and still give finite statistics. Fix $k\ge3$. Pick $m-k$ rows with probability proportional to the reciprocal of their volume and project the other rows perpendicular to them. In that $k$-dimensional space, take the largest subset of lines with pairwise sine of angle at least $m^{-1/(k-1)}$. Its size divided by $m$ must tend to zero in probability. This is randomness in the choice of rows from a fixed matrix. The [projection tests](crowding/) compute the finite distribution for $k=3$ after normalizing and whitening the supplied directions.

The same hypothesis restricts the sampled rows themselves. Put $X=\sqrt m A$. Fix $h\ge2$ and choose $m-h$ rows by the same rule. For each $a,\eta>0$ there must be a probability bounded away from zero that fewer than an $\eta$ fraction of the selected rows are at distance at least $a$ from the span of the others. The bound can depend on the cutoffs.

There is also a test using only determinants. For $S_h$ the average of $1/\sqrt{\det(X_K X_K^\top)}$ over sets of size $m-h$, put $R_h=S_{h+2}/(h S_h)$. For every fixed $h\ge1$, the three quantities $R_h$, $R_{h+1}-R_h$ and $1-R_{h+1}$ must all have positive limit inferior. The [finite tests](crowding/#distances-before-and-after-deleting-a-row) give rigorous intervals. No dimension threshold for applying the asymptotic result to individual designs is known here.

The [sparse column shift](volumes.pdf) shows why testing one array at each dimension is insufficient. Add a deterministic vector of norm $m/\sqrt t$, for fixed $t>0$, on $p$ equally weighted rows of one column of a standard Gaussian matrix, then whiten the columns. The mean reciprocal volumes over row subsets change scale at $p=\tfrac12\log_2 m+O(1)$. With $p=\lceil(\log_2 m)/4\rceil$ one can select a deterministic sequence passing every fixed strict volume inequality even though $\omega^{1/m}\to1/4$. Its sampled row distances violate the separate necessary condition above. Removing the shifted rows and projecting off equally many unshifted ones also exposes the failure of a necessary volume gap. The example illustrates the extra information in tests applied to projections and deletions.

The [restriction search](volumes/) certifies every way to project off one row and omit another, with column whitening in the reduced dimension. Across three inputs it tests 338 ordered pairs and 90,756 square blocks including the input scores. Two searches have a unique winner. In the other, 78 scores occupy the same uppermost interval of width $10^{-10}$.

The proof of the angular estimate also gives $\omega(A)^2\|A_B^{-1}\|_{\mathrm F}^2\le 2-1/m$ for every square block of any full-spark real array with at least one extra row, with $\omega$ defined by the square blocks. This estimate needs no restriction on the row lengths. [A Lean proof](lean/ExchangeTrace.lean) gives the equivalent bound on the squared lengths of the dual basis.

The two-circle construction gives $0.4784266948571<\beta_{\rm grid}<0.4784266948574$. Set the aspect ratio to $0.83455949927514$. Put $m+\lfloor0.10949385m\rfloor$ of the $2m$ nodes on the first circle and the rest on the second, then delete the last node of the second. The [construction and verifier](elliptic/) specify the phase and balancing. This fixed choice attains a limiting base in the same interval. For equal populations the optimized score has order $m^{-1/4}\beta_*^m$ with $\beta_*=0.47817027873658\ldots$.

| Dimension | Measurements | Unrestricted optimum |
| ---: | ---: | --- |
| 2 | 3 | $1/\sqrt{2}$ |
| 3 | 5 | $0.35857017363628716 < \Omega_3 < 0.35857017363628717$ |
| 4 | 7 | $0.18452481556396 < \Omega_4 < 0.18452481556397$ |

Among three unoriented lines in the plane two have angle at most $\pi/3$, and equally spaced lines attain the optimum. The three-dimensional value follows from the two-surplus theorem. For dimension four the [winning certificate](four/certificates/class-06.json) specifies a root of a quadratic system, with a proof that it beats the other ten classes.

## How the objective changes the design

For seven measurements in dimension four, the [energy and amplification certificates](criteria/) and [individual error certificates](radius/) determine the following additional optima. Each number in the last column is a lower endpoint with an interval of width $10^{-12}$.

| Objective | Constraint | Endpoint |
| --- | --- | ---: |
| Maximize $\tau_\infty$ | Each row of length at most one | 0.094862714353 |
| Maximize $\omega$ | Orthonormal columns | 0.137689665150 |
| Minimize $\|A\|_2/\omega$ | Full spark | 7.262709215724 |
| Maximize $\omega$ | Total squared row lengths at most seven | 0.184961288304 |
| Minimize least-squares amplification $K$ | Total squared row lengths at most seven | 10.733511643749 |
| Minimize $K$ | Each row of length at most one | 10.759949797410 |

For the last objective, the [rounded integer directions](criteria/row-k-direction.json) have [certified amplification](criteria/row-k-gain.json) below 10.759949797415. The exact maximizer of $\omega$ under the same row bound has $K>10.769$. This is a strict but small gain for worst-case least squares. It comes with a smaller lower Lipschitz constant.

At $n=2m$ and $n=2m+1$, [near-square erasure bounds](near.pdf) give deterministic upper bounds of orders $m^{-3/2}\log m$ and $m^{-7/6}\log m$ on the real lower Lipschitz constant. At $m=3,n=6$, the maximum under either the row bound or the total squared length bound six is $\sqrt{1-1/\sqrt5}$, attained just by the icosahedral axes up to equivalence. Above the critical count the lower constant uses both sides of a partition, so it may differ from the worst square block.

## What a bound on each measurement guarantees

For $n=2m-1$ let $\tau_\infty=\min_{|B|=m,\ \|u\|_2=1}\|A_Bu\|_\infty$. This is the exact lower Lipschitz constant for amplitudes in the maximum norm. It also equals the smallest maximum Euclidean row change that destroys injectivity. For unit rows constrained to stay unit, the smallest maximum rotation angle is $\arcsin\tau_\infty$.

The [power estimate](gain.pdf) gives $\tau_\infty\le C m^{-5/2-2/79}$ for every design under the row budget. The inequalities $\omega/\sqrt m\le\tau_\infty\le\omega$ make the universal exponential question equivalent for the two criteria. A worst block for either criterion has a simple test. The coordinates of every exterior row in the block basis must have the same sign pattern up to overall reversal. For the maximum norm only one corner per surviving block is needed.

One [noise-independent decoder](radius.pdf) guarantees error at most $\|e\|_\infty/\tau_\infty$ when $\|e\|_\infty<c\|x\|_2$. One may take $c=\tau_\infty/2$ in dimensions two through four and $c=\tau_\infty^2/(1+2\tau_\infty)$ for larger dimensions. Dimension-five examples rule out a uniformly larger order than $\tau_\infty^2$ for that error multiplier. A [rational implementation and separate checker](radius/) cover dimensions two through four with an explicit rounding allowance.

At seven rows the best design for $\omega$ has $\tau_\infty$ about 0.092478. Optimizing $\tau_\infty$ raises this to about 0.094863. In dimension ten [refining the directions](radius/refined/m10.json) improves $\tau_\infty$ from 0.000663855 to 0.000734393 while $\omega$ falls from 0.001892126 to 0.001724891. Both scores are certified. The latter design has no global optimality guarantee.

## What changes under small perturbations of the sensors

Take any deterministic sequence $A_m$ with bounded row lengths. Let $G_m$ have independent standard Gaussian entries and put $M_m=A_m+\tau_m G_m/\sqrt m$. For $0<\tau_m\le1$ and $m\sqrt{\log m}\,\tau_m\to\infty$, the [perturbation theorem](smoothing.pdf) gives, at $n=2m-1$, almost surely

$$
\omega(M_m)^{1/m}\longrightarrow\tfrac14,\qquad
\frac1m\log\#\{B:|B|=m,\ \sigma_{\min}((M_m)_B)\le e^{-am}\}
  \longrightarrow \log 4-a\quad(0<a<\log 4).
$$

This includes $\tau_m=1/m$ and permits renormalizing each row. The center is fixed before the random draw. The theorem leaves $\tau_m=0$ open. The [thin slab argument](incidence.pdf) takes a different route without random perturbations. It needs a five-dimensional projection whose normalized sites and coefficients meet explicit distribution and reciprocal-volume hypotheses.

## Scope of the comparisons

* **Positive minors.** If an ordering and row signs make all ordered maximal minors positive, the optimal critical score is asymptotic to $2^{5/4} n^{3/4}e^{-2Gn/\pi}$ for Catalan's constant $G$. Gaussian weights on consecutive Fourier modes achieve this. Under the additional constraint that $A^\top A$ is scalar, equal weights are [optimal for every size](exchange.pdf), with critical score asymptotic to $4\sqrt n\,e^{-2Gn/\pi}$.
* **Partial positivity.** The concentration theorem also obstructs a bounded rank increase under multiplication by a diagonal matrix with distinct real or unit-circle entries. It applies to real evaluations on curves admitting a bounded-degree real function. None of these hypotheses is imposed in the original question.
* **Cyclic column spaces.** These allow arbitrary bases in a shift-invariant subspace, row signs and permutations. In dimension ten the [integer directions](certificates/frames/m10.json) have score above $0.0018921256$ and the [tight design](certificates/tight/m10.json) exceeds $0.0015782196$. The [entire cyclic class](certificates/cyclic/cyclic-10.json) has optimum at most $0.0003209$. No global optimum in dimension ten follows.
* **Paley–Seidel.** The one-deletion frame at $p=37$, $m=19$, has score in $(0.000004473894,0.000004473895]$. The calculation checks 353,303 orbits covering 35,345,263,800 half sets, half of which omit the deleted row. See [certificate inputs](certificates/paley/).
* **Fixed surplus.** For $n=2^s=m+3$, a self-contained construction gives $\tau\ge c n^{-1/2-\log_2(15/4)}$. The proof transfers planar strip widths to orthogonal complements. This disproves **Conjecture 5.2** at $k=3$ even with fixed polylogarithmic slack. When $m>4$ these counts fall below the real phase retrieval threshold. The exponential question is **Conjecture 5.1**.

## What the score means for recovery

Use $d(x,y)=\min(\|x-y\|_2,\|x+y\|_2)$. At the critical count, $x\mapsto |Ax|$ has optimal lower Lipschitz constant $\omega(A)$ and upper constant $\|A\|_2$. For full spark the inverse on the image has Lipschitz constant $1/\omega(A)$. The condition number is $\|A\|_2/\omega(A)$.

For additive amplitude error $e$, the [common center decoder](decoder/) guarantees $d(\widehat x,x)\le \|e\|/w$ whenever $0<w\le\omega(A)$ and $\|e\|<c_m w\|x\|$, with $c_m=1/\sqrt3$ in even dimension and $\sqrt{2/5}$ in odd dimension. With $\|x\|\ge R$ and $\|e\|\le\varepsilon<c_m\omega R$, the optimal worst error over all decoders is exactly $\varepsilon/\omega$. There is no upper limit on signal norm in this statement.

For global least squares after clipping negative amplitudes to zero, put $G=A^\top A$ and $G_B=A_B^\top A_B$. The exact worst error per unit noise is

$$
 K=\sqrt{\max_{|B|=m}\lambda_{\max}(4G_B^{-1}-3G^{-1})}.
$$

Even at arbitrarily small relative noise the worst-case ratio $\omega K$ lies in $[\sqrt{4-3/m},2)$. The [exact amplification checker](decoder/#worst-amplification-of-clipped-least-squares) gives $1057.01165926\le K<1057.01165927$ for the rank-ten integer directions. Squared intensities use a different model.

Even with five measurements in dimension three, the best designs for the two objectives differ. Writing $\phi=(1+\sqrt5)/2$, the largest squared lower constant is $5/(13+16\phi)$, while the smallest squared least-squares amplification is $(43+64\phi)/5$. [Theorem 4.2](recovery.pdf) gives the two inequivalent unit-row arrays and proves uniqueness for each objective.

For fixed full-spark $A$, uniform unit signals and clipped measurements $(|Ax|+t g)_+$ with independent standard Gaussian $g$, the quadratic coefficient in the mean squared error of global least squares is $\operatorname{tr}((A^\top A)^{-1})$. Both the quadratic and cubic coefficients are minimized exactly by unit norm tight frames. The higher-order terms and noise range matter at fixed noise.

In [32,768 paired synthetic trials](data/paired.csv) per dimension at $t=0.05/\sqrt m$, the dimension-seven balanced design reduced RMS error from 0.05308 for the conventional harmonic frame to 0.03901. Counts above 0.2 fell from 83 to 2. The medians were 0.03587 and 0.03586. The ranking can reverse for other designs and noise levels in the [replicated comparison](data/summary.csv). Physical sensors, photon statistics, calibration error and large-scale decoding speed were not tested.

In a separate [calibration experiment](calibration/) the dimension-seven design had worst-block score $0.054081$ before perturbations. The median over 32 rounded perturbed arrays at $\tau=1/7$ was $0.000251293$. For the same 8192 signals and noisy data, RMS reconstruction error was 0.04018 when least squares used the realized sensor rows and 0.16564 when it used the nominal ones. The simulated errors and the exact brackets for the realized arrays are separate outputs.

The starting question is [Balan and Wang, Section 5](https://www.cscamm.umd.edu/publications/ACHA2015paper_CS-16-05.pdf#page=16), also [Randomstrasse101, Conjecture 20](https://randomstrasse101.math.ethz.ch/posts/StablePhaseRetrieval/). See the [source check](status.md) for the Gaussian theorem, subsequent universality results and public trackers.
