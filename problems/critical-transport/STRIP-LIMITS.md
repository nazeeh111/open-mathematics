# Which levels does a critical polymer cross just once?

[**What remains open**](HANDOFF.md) · [**Read the paper**](output/pdf/strip-universality.pdf) · [**Download the interactive experiment**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Levels.html) · [**Check all 8,001 pairs**](LEVELS.md) · [**Reproduce the calculations**](verification.md#strip-limits)

Take a self-avoiding walk on the honeycomb lattice. It starts at the bottom of a strip and ends anywhere on top. A short path generally weighs more than a long one. The rule for the weight comes from the critical fugacity. We sum over all lengths.

Mark the levels where the path crosses just once. A mark splits the path into two independent pieces once we translate their starting points. Discard the horizontal positions and keep all those heights.

![One 32-row illustration, followed by measured results at 128 rows for five forecasts.](media/strip-prediction.png)

**The proposed theorem identifies the limiting set of heights.** It has the same law as the corresponding heights of a particular continuum random curve, a strip Schramm–Loewner evolution with parameter 8/3 and a random upper endpoint. It also has a construction from an ordinary walk on the integers. The lattice argument gives joint convergence of the closed set and its normalized counting measure. The comparison with the continuum curve identifies the law of the set. It does not recover the shape of the planar path or its winding.

This is a working paper for independent scrutiny. Its proofs use the finite integrable identities and bounds listed [below](#what-the-argument-uses). The numerical checks test particular consequences. They cannot certify a limiting argument.

## A square root of random walk returns

A fair walk on the integers is back at zero after $2n$ steps with probability

$$ q_n=\binom{2n}{n}/4^n. $$

Take $w_n=\sqrt{q_n}$. There is an honest probability law for positive integer gaps with renewal probabilities $w_n$. Start at zero, keep adding independent gaps, condition on hitting $N$ and divide all the marked positions by $N$. The working proof gives this one-dimensional construction and the polymer the same limiting law for their sets of marks.

**Why call it a square root?** Take two independent copies of the construction and keep only the positions where both have a mark. At every finite size the result is exactly the zero times of an ordinary walk conditioned to return. At the continuum limit the common heights of two independent polymer sets are the zeros of a Brownian bridge. The proof checks the passage to intersections, a step which can fail for converging closed sets.

The construction made a [public forecast of the widest uncut piece](https://github.com/nazeeh111/open-mathematics/blob/20165051b7e5bd1762ec57f383b2519f87b2d830/problems/critical-transport/notes/root-walk-protocol.md). We recorded [all 488 predicted cumulative probabilities](https://github.com/nazeeh111/open-mathematics/blob/f9308bd1fcb9a6d24eea2d50898202fb397b4f1d/problems/critical-transport/results/root_forecasts.csv) before computing this statistic from the known polymer masses.

| At 128 rows | One polymer | Cuts common to two polymers |
|---|---:|---:|
| Largest error over all thresholds | 4.7665 points | 7.5129 points |
| Predicted chance of a piece taller than half the strip | 14.0786% | 41.2833% |
| Calculated probability | 12.8561% | 35.1692% |

Both cumulative comparisons passed a 10-percentage-point target. The two-polymer half-strip forecast missed the separate 6-percentage-point target. Its continuum prediction of 41.4214% missed too. [Walk-only program](src/root_predict.py) · [Polymer calculation](src/root_measure.py) · [All scores](results/root_scores.csv) · [Proof of the intersection law](paper/edge_root.tex)

## One in seven

Choose two independent uniform heights in the strip. There is no conditioning on what happens at the chosen levels. In the limit the probability that both heights lie inside the same uncut piece is **1/7**.

To see where seven comes from, look at the piece containing the first height. The fractions of the strip below it, occupied by it and above it have a joint Dirichlet distribution with parameters $3/4,1/4,3/4$. The expected size of the middle part is $1/(3+1+3)$. That is the chance the second height lands there. [Gap law and proof](paper/edge_heights.tex) · [Finite checks through 128 rows](results/level_gaps.csv)

## When prediction breaks

In the [pair experiment](LEVELS.md) the probes are chosen first and **every probe must be crossed once**. What if we demand more probes? Let $N$ be the height in rows. There is a threshold at $N^{3/7}$ probes on regular strips.

| Number of probes | Maximum event error as a probability |
|---|---|
| Much smaller than $N^{3/7}$ | Tends to zero |
| A fixed positive multiple of $N^{3/7}$ | Tends to a number strictly between zero and one |
| Much larger than $N^{3/7}$, still a vanishing fraction of $N$ | Tends to one |

The cause is visible in the smallest gaps. A gap of one row is rare, but sampling more levels creates more opportunities. At the threshold, the counts for each fixed list of short gap sizes converge to independent Poisson variables. The full limiting discrepancy depends on all their means. The proof uses the five exact formulas. The finite test scores the actual submitted decimal forecasts. [Forecast theorem](paper/edge_prediction.tex) · [The breakdown proof](paper/edge_break.tex) · [Microscopic ratios](results/short_gap.csv)

## A transition at four paths

Take several independent polymers and mark only the levels where every path crosses once. They need not cross at the same horizontal location. The paths may overlap. For one, two and three copies the limiting sets have dimensions $3/4$, $1/2$ and $1/4$. At four copies the common marks move out of any fixed interior band in probability, even as their number grows.

With four polymers the chance of finding any common mark in the middle half falls from 65.63% at 16 rows to 43.63% at 128. Given a hit, the average count there rises from 2.82 to 4.31. The chance falls like the inverse logarithm and the conditional count grows like the logarithm. The mean over all trials approaches a positive constant. All four [predictions](notes/replicas-protocol.md) passed at 128 rows using the already measured single-bridge inputs. [Measured values](results/replicas.csv) · [Scores](results/replica_scores.csv)

Now give each shared mark a reward. The change in free energy is a power law for one through three copies. Four copies give an essential singularity. Five or more require a positive reward before the free energy changes. The derivative jumps from nine copies onward. The same transition laws apply to returns of a walk with independent sign coordinates in dimension $d$ and $2d$ polymer copies. This concerns the auxiliary walk in higher dimensions. [Proof and hypotheses](paper/edge_replicas.tex)

## Which microscopic angles survive?

A strip may be assembled from layers of rhombi with different inclinations. For this integrable family two measurements are exactly unchanged by permuting the rows or reflecting an individual angle. Other changes can leave a much smaller trace.

Let $H$ be the perpendicular height in regular-row units. Use $m$ for the first horizontal displacement moment of rightward returns to the starting edge, and $B$ for the total critical weight of crossings to the other edge. These are unnormalized quantities.

$$
m\sim 0.45112843079865\ H^{3/4},\qquad
B\sim 0.96253140364587\ H^{-1/4}.
$$

The coefficients have explicit formulas. The same physical height predicts the leading behavior for every sequence of allowed angles. The precise result uses the Yang–Baxter weights specified in the [model](paper/edge_statement.tex).

- At 256 regular rows the raw return-moment estimate missed by 1.09446%. Taking a difference from 128 rows reduced that to 0.10759%. [Original prediction](notes/arch-protocol.md) · [Scores](results/arch_scores.csv)
- For square and mixed-angle strips at 64 rows, the absolute crossing errors were 0.2653% and 0.2793%. [Protocol](notes/angle-mass-protocol.md) · [All six comparisons](results/angle_scores.csv)
- At equal physical height the first possible difference is suppressed by four powers of strip size, up to arbitrarily small exponent loss. The odd multiples of three cancel in a series for the row factors. The fifth and seventh harmonics, sums of the sines of five and seven times the row angles, are the next two coordinates that can matter. [The argument](paper/edge_memory.tex) · [Why the third harmonic disappears](paper/edge_modes.tex)

In the [equal-height test](notes/harmonics-protocol.md) the variation between the two most distinct 64-row strips was just **9.66 parts per trillion** of the reference mass. Using the two harmonics and measurements on the other strips gave a relative error of **8.06 parts per trillion of the held-out difference itself**. These are different denominators. Independent linear systems with outward rounding agreed in all 20 shared cases. [Arch derivative](src/harmonics.py) · [Scalar interpolation](src/harmonic_dual.py) · [Scores](results/harmonic_scores.csv)

## A failed prediction with an exact identity behind it

Start two paths at neighboring ports. One may return to a more distant starting-side port. The other must reach the opposite edge. A finite identity relates their disjointness to the mass of two disjoint crossings. In the half-plane, draw a critical arch conditioned to return to the right. From one port past its end, start an independent infinite bridge built from irreducible pieces. Their probability of avoiding each other is $1-1/\sqrt2$.

Both [original scale predictions](notes/neighbors-protocol.md) missed by 29.06% against a 5% tolerance. The conversion omitted one factor from an outer-row turn. A later proof gives the corrected limiting coefficient. Its finite discrepancy was 1.22%. The correction came after the measurements. [Counting argument](paper/edge_neighbors.tex) · [Corrected amplitude](paper/edge_memory.tex) · [Both records](results/neighbors_scores.csv)

## What the argument uses

1. The [local observable](https://arxiv.org/abs/1402.5376) and [rhombic walk](https://arxiv.org/abs/1708.00395) give conservation and the tile conventions. The [strip mass preprint](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf) supplies a finite polynomial identity. A positive ensemble and a comparison near its singular endpoint give the return amplitude. A boundary step gives the crossing amplitude.
2. The sharper comparison uses the [double-row construction](https://github.com/openai/math/blob/main/preprints/Uniform-marked-polygon-estimates-and-sharp-finite-bridge-moments-September-26-2026/main.pdf) and a [regular-strip residual lower bound](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf). This is a stronger input than the first amplitude proof uses.
3. The continuum identification uses [chordal restriction](https://arxiv.org/abs/math/0209343) and [bridge decomposition](https://arxiv.org/abs/0909.0203). The lattice proof does not assume convergence of planar polymer traces.
4. The random-walk construction and the common-mark transition use regeneration, meaning that a cut permits a fresh independent start. This step no longer needs the planar geometry.

The full fixed-endpoint polymer avoidance conjecture and the scaling limits of the dilute loop family remain open in this work. The companion [research report](output/pdf/critical-transport.pdf) discusses those questions, solvable boundary responses, recursive systems and limitations of an automatic classification algorithm.

[Back to the collection](README.md) · [Paper source](paper/edge.tex) · [Archived computations](results/) · [Run the checks](verification.md)
