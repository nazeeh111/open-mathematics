# Can a magnet predict a polymer?

In a strip 128 rows high, a magnet and an ordinary walk predicted the distribution of pairs of levels crossed just once by a critical polymer. **The worst error over any collection of the 8,001 possible pairs was 0.340 percentage points.** The walk alone was closer at 0.167. Neither rule fitted polymer measurements.

[**Try the experiment offline**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Levels.html) · [**See the forecast before the count**](https://github.com/nazeeh111/open-mathematics/blob/304b98e705c8c7f6c9a63beee734c52cd9af0030/problems/critical-transport/notes/levels-protocol.md) · [**Check all five scores**](LEVELS.md) · [**Research assessment**](HANDOFF.md) · [**Download the package**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/critical-transport.zip)

[![A honeycomb walk with one piece highlighted and results for five predictions of successful pairs.](media/strip-prediction.png)](LEVELS.md)

The polymer starts at a fixed bottom port and can finish anywhere along the top. Choose two distinct interior levels uniformly before drawing the path. Keep a trial if each level is crossed just once. Among retained trials, how often is one level in the bottom quarter and the other in the top quarter?

| Prediction | Probability |
|---|---:|
| Magnet and walk | 14.50554% |
| Walk alone | 14.49257% |
| Polymer calculation | **14.47221%** |

Each successful pair splits a path into three independent crossings after translation. The [calculation](LEVELS.md) uses one growing linear system for strip masses in place of enumerating all paths of arbitrary length. The forecast preceded the larger crossing calculations. Earlier small strips were known. The 8,001 entries are one probability distribution.

## What the mathematics explains

The [working paper](output/pdf/strip-universality.pdf) studies the full set of heights crossed just once. Its argument uses a finite polynomial identity from a recent preprint to obtain a leading constant for crossing mass. This permits a scaling limit for the heights, even when successive rows have different angles in the stated integrable model.

- **A fair coin gives a second construction.** Take the square roots of the return probabilities of an ordinary walk. They generate random sets with the same proposed height limit. Two independent copies of this construction intersect to give exactly the law of the ordinary walk’s zero times, even at finite size.
- **One in seven** is the limiting probability that two uniform heights lie in the same uncut piece. This question has no success condition.
- **Prediction has a limit.** All five rules share a leading power. At about $N^{3/7}$ successful probes in $N$ regular rows, microscopic gaps distinguish the rules. The sharper proof uses additional integrable estimates.

[Read the guide and assumptions](STRIP-LIMITS.md) · [Check the one-dimensional construction](paper/edge_root.tex) · [See why some predictions missed](results/root_scores.csv)

## The original fixed-endpoint question remains open

Delete an obstacle attached to the boundary, away from two fixed endpoints. Let $R_0$ be the polymer avoidance probability, $R_w$ the after-to-before ratio of killed-walk Green functions and $R_1$ the corresponding ratio of free Ising correlations. Let $Q$ be the ratio of continuum excursion kernels. The proposed limit is

$$
   R_0^8,\qquad R_w^5,\qquad R_1^{10}\quad\longrightarrow\quad Q^5 .
$$

The [walk and magnet arguments](paper/planar.tex) apply to regular approximations with matching endpoint neighborhoods. **The polymer limit is unproved.** The strip result discards horizontal positions. The [final attempt](POSITION.md) proves that a specific way of retaining position breaks the commuting transfer calculation already at four sites. The [handoff](HANDOFF.md) identifies a spatial cancellation estimate that would justify reopening the problem.

[![One sampled self-avoiding path and two comparisons across all 256 patterns of visits to eight regions.](media/eight-probes.png)](paper/words.tex)

On a centered 992-site lattice the blend $R_1^{3/4}R_w^{1/4}$ predicted the full law of visits to eight regions with maximum event error **0.480 percentage points**. The walk alone missed by 3.764 and the magnet alone by 2.888. Adding information about which side of the path contains two points broke the prediction. **98 of 1,024 weights became negative.** An [integer certificate](results/side_obstruction.json) and [proof](paper/sides.tex) keep that failure reproducible.

[Download the six experiments](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Lab.html) · [Inspect all patterns](results/words.csv) · [Review the prospective side test](FORECAST.md) · [See the local discrepancy](paper/defects.tex)

## Which microscopic details survive?

Record a block's response to each allowed exterior. Two internal states can be merged exactly if every exterior gives the same answer. [Boundary composition](paper/operators.tex) makes this criterion computable on some graphs. For general planar polymer connections the number of linear coordinates needed to retain every formal response grows exponentially.

| Question | Result and limitation |
|---|---|
| Can a walk reconstruct a magnet? | [Eleven exact readings](LAYERS.md) gave 72 magnetic predictions, checked to within $4.509\cdot10^{-15}$ by integer bounds. The inverse problem can be unstable with noise. |
| Does the order of layers matter? | [Reorder 48 seams](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Seams.html) in a magnet with 16,777,217 rows. Total transmission stays fixed while the width grows by a factor of 3,344.37. [Exact calculation](src/forty_eight.py) |
| Does the blend recover sideways motion? | At twelve rows it [missed a 5% slope target](STRIP.md) with worst error 5.3624%. |
| Can one loop gas predict others? | [Prospective tests](FOLLOWUP.md) are sensitive to tensor truncation. There is no proved truncation bound. |
| Can local rules predict a transition? | [Two activation models](output/pdf/critical-laws.pdf) give the same fourth-root law. The calculation requires specified recursion hypotheses. |
| What changes in higher dimensions? | [A spherical magnet](paper/sphere.tex) has dimension-dependent corrections. [276 checks](results/sphere_certificate.csv) bound its finite responses. |

## Choose a paper

These are working manuscripts for verification. The strip paper contains the new height results. The other focused papers draw on the [research report](output/pdf/critical-transport.pdf). The claims below refer to the stated models and hypotheses. There is no claim of priority or external peer review.

| Question | Manuscript and scope |
| --- | --- |
| Which levels does a polymer cross just once? | [Strip limits, angular corrections and the walk construction](output/pdf/strip-universality.pdf) Explicit amplitudes for rhombic strips, a closed-set limit, a prediction threshold and interacting copies. |
| How much can the order of a few layers change? | [What can 48 seams change in a magnet?](output/pdf/layered-magnets.pdf) An exact walk, an inverse problem, a logarithmic threshold and different limiting profiles for ordered and disordered layers. |
| Why does seven appear in polymer bridges? | [A lattice variance identity](output/pdf/lattice-bridges.pdf) A height-weighted comparison and infinite-strip slope estimates through 16 rows. The new strip paper verifies the criterion for the discounted limit. |
| Can one infer a critical law from microscopic tables? | [When can a computer find the critical law?](output/pdf/critical-laws.pdf) A terminating calculation for monotone polynomial recursions with a primitive critical linearization. A seeded stochastic example has undecidable joint exponents despite identical marginal laws. |
| How far sideways can a bridge move? | [Displacements and two clocks](output/pdf/bridge-slopes.pdf) A proposed transform for a single irreducible continuum bridge, an exact factor of seven in variance and a stable length clock of index 9/16. |
| Can the length of a random curve be read from two colors? | [Changes of side](output/pdf/side-length.pdf) An argument for recovering the natural occupation measure of a simple Schramm–Loewner evolution (SLE) from grid observations. |
| What would settle the polymer limit? | [Boundary responses and ordered walks](output/pdf/ordered-walks.pdf) Conditional implications for aligned polygons and fixed numbers of irreducible bridges. |
| How much does moving an endpoint matter? | [Endpoint stability](output/pdf/endpoint-stability.pdf) A quantitative argument using three finite estimates from recent preprints. |
| Which boundary inequalities can fail? | [Four sharp thresholds](output/pdf/boundary-order.pdf) Exact results for outerplane graphs of degree at most three and girth at least six. |
| Can a probability test force 5/8? | [Finite restriction tests](output/pdf/finite-restriction.pdf) A hierarchy of positivity constraints and integer witnesses. |
| Can a walk predict how often a loop surrounds two points? | [Common loops](output/pdf/common-loops.pdf) A sharp boundary asymptotic and conditional loop law within a simple conformal loop ensemble (CLE). |
| When can a loop field be Gaussian? | [Nesting fields](output/pdf/nesting-fields.pdf) A proposed answer to [Miller, Watson and Wilson's Question 3](https://arxiv.org/abs/1401.0218) for their centered ball-cutoff field under the finite second moment hypothesis, and inverse results for simple CLE. |

**Scope.** This project does not establish the unconditional scaling limit of critical self-avoiding walks or the general dilute honeycomb loop family. The continuum arguments start with SLE or CLE. The finite counts, conditional reductions and continuum proofs play different roles. The algorithmic obstruction concerns a broad class of seeded dynamics. It leaves particular physical systems open to exact analysis.

[Run the checks](verification.md) · [Full source](src/) · [Data](results/) · [Protocols](notes/) · [Typesetting source](paper/) · [Open Mathematics](https://github.com/nazeeh111/open-mathematics)
