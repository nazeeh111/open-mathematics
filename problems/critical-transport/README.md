# Can a magnet predict a polymer?

**A magnet and an ordinary walk predicted 8,001 probabilities before the polymer calculation.** Across any collection of pairs, the largest error was **0.340 percentage points**. The walk alone did even better. Neither rule fitted a polymer measurement.

[**Try it offline**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Levels.html) · [**See the public prediction**](https://github.com/nazeeh111/open-mathematics/blob/304b98e705c8c7f6c9a63beee734c52cd9af0030/problems/critical-transport/notes/levels-protocol.md) · [**Check all five scores**](LEVELS.md) · [**The strip theorems**](STRIP-LIMITS.md) · [**Get the research package**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/critical-transport.zip)

[![Critical honeycomb walk with a highlighted piece, a comparison of the measured and predicted outer-quarter probabilities and the maximum errors of five predictors.](media/strip-prediction.png)](LEVELS.md)

A critical self-avoiding walk starts at the bottom of a strip and can finish anywhere on top. Choose two different levels uniformly. Keep the trial if **each level is crossed just once**. Among those trials, how often is one level in the bottom quarter and the other in the top quarter?

The [public prediction](notes/levels-protocol.md) was **14.50554%**. Summing over the polymer paths gave **14.47221%**. A single growing system of linear equations replaced a sum over paths of arbitrary length in a horizontally infinite strip. [Read the experiment](LEVELS.md) · [Inspect the polymer bounds](results/level_law.csv)

## What can a fair coin tell us about a polymer?

A walk on the integers returns to zero after $2n$ steps with probability $q_n=\binom{2n}{n}/4^n$. Taking the square root gives a rule for generating heights from independent gaps. The [strip paper](output/pdf/strip-universality.pdf) gives a proof that the resulting set and the polymer’s single-crossing heights have the same limit. Intersect two independent copies and the limit is the set of zeros of a Brownian bridge.

- **One in seven** is the limiting chance that two independent uniform heights occupy the same uncut piece. There is no success condition in this experiment.
- **Four polymers** mark a transition. The average number of levels in the middle half crossed once by every path approaches a positive constant, yet the chance of seeing any tends to zero. The levels arrive in clusters.
- **Microscopic information returns** when the number of probes grows. On a strip of $N$ regular rows the threshold is $N^{3/7}$. At that scale, counts of short gaps determine the full limiting discrepancy between the five forecasts and the polymer law.

The argument identifies one projection of a planar path. It leaves the full self-avoiding curve and dilute loop scaling-limit problems open. [Read the results and their assumptions](STRIP-LIMITS.md) · [Why two predictions missed](results/neighbors_scores.csv) · [The largest-gap scores](results/root_scores.csv)

## What about fixed endpoints?

**A magnet and a random walk predicted all 256 ways a critical polymer could visit eight regions.** On the centered 992-site honeycomb lattice, the largest probability error for *any event built from those eight yes-or-no answers* was **0.480 percentage points**. The prediction used no fitted polymer data.

[**Download the offline lab**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Lab.html) · [**Read the full study**](output/pdf/critical-transport.pdf) · [**Reorder 48 seams**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Seams.html) · [**Get the research package**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/critical-transport.zip) · [Verify the results](verification.md)

![A sampled self-avoiding path from a to b visits regions 2, 4 and 6. The scatter plot compares all 256 probabilities with the same predictions after discarding correlations.](media/eight-probes.png)

*The green path is one example. The numbers come from summing the weights of every admissible path. On the right, each dot is a different pattern. Points on the diagonal have a perfect forecast. Both axes use logarithmic scales.*

## Try the prediction

Save [Lab.html](Lab.html) and open it locally. If GitHub shows the source, use **Download raw file**. The six experiments run without a server or network connection. Open **Eight probes**, choose a set of regions and decide whether to test exact visits, required visits or avoidance. Reveal the polymer sum only after reading the forecast.

How can two simpler systems say anything about a path that remembers every site it has visited?

1. Cut out a set of regions. Measure how much the correlation of two free boundary spins changes. Call the after-to-before ratio $R_1$.
2. Keep the remaining edges of the same graph. A walk dies when it chooses a missing edge. Measure the corresponding ratio $R_w$ of expected visits to the final point.
3. Predict the chance that the critical polymer misses the cut by $R_1^{3/4}R_w^{1/4}$. Do this for all subsets. Inclusion and exclusion convert the avoidance probabilities into a forecast for every visit pattern.

Both numerical exponents in the combined rule were fixed before this experiment. The predicted continuum laws motivate the rule. They allow many blends, and give no guarantee that this one is optimal on a finite graph.

| Centered 31 × 32 lattice | Largest error over events |
| --- | ---: |
| Independent visits, keeping the same eight forecast marginals | 35.5204 percentage points |
| Walk alone | 3.7643 percentage points |
| Magnet alone | 2.8875 percentage points |
| **Magnet and walk** | **0.4798 percentage points** |

This maximum equals total variation distance between the two probability laws. Discarding the dependence makes the error about **74 times larger**. The two most likely patterns are mirror partners under a half-turn. Each was predicted at 4.5717% and counted at 4.5424%. A second calculation using separate deletions checks the distance. [Protocol](notes/words-protocol.md) · [Predictions](results/word_forecasts.csv) · [Full counts](results/words.csv) · [All comparisons](results/word_scores.csv) · [Error bounds](paper/words.tex)

## A prediction readers could check before the count

Can the polymer turn back so far that two points end up on the *opposite* sides from their apparent order? We [published the prediction and scoring rules](https://github.com/nazeeh111/open-mathematics/blob/b173485df7ea9e14c3ecb2af93b1cb1702a5976a/problems/critical-transport/FORECAST.md) before computing this new pair of side measurements. The earlier eight-region results were already known.

<details>
<summary><strong>Reveal the rare-event result</strong></summary>

![A 185-step example doubles back around two marked faces. The forecast of a reversal is 1.2024 percent, and the polymer count gives 1.2922 percent.](media/reversal.png)

The two-point forecast missed by **0.0898 percentage points**. For this uncut event, ordinary walks on the graph of faces supply both inputs. The formula uses the [two-point observable proved for SLE by Beliaev and Johansson Viklund](https://arxiv.org/abs/1012.5206). In the drawing, a ray upward crosses the path once from A and twice from B. The two points are on reversed sides.

The magnet enters when we add the eight visit bits. That makes 1,024 possible outcomes. In the centered primary test, **98 of the predicted weights are negative**. A two-obstacle example proves a stronger failure after shifting one endpoint. Every geometric blend from the walk-only rule to the magnet-only rule gives a negative answer there. All the signed entries remain in the archive.

[Uncut counts](results/side_laws.csv) · [Combined scores](results/side_scores.csv) · [Integer certificate](results/side_obstruction.json) · [Proof and algorithm](paper/sides.tex)

</details>

The failure goes beyond this particular estimator. The polymer's own side data violate a necessary inequality for **every possible conformal placement** of the two points in 65 of 91 pairs on the largest middle row. The main pair's violation shrinks with refinement. This finite obstruction leaves open whether it disappears in the limit. [Chart theorem](paper/side_kernel.tex) · [All 152 bounds](results/seam_bounds.csv)

## What survives a change of scale?

A common object runs through the study. Cut a region out of a physical system. Record its response to every allowed exterior. Joining two regions then becomes a calculation on their boundaries. Two internal states can be merged exactly if every allowed exterior gives the same response. Which states survive depends on what the experiment asks.

On a recursive graph, three connections can be enough. On an ordinary planar cut the linear dimension needed to preserve all polymer connections grows exponentially. This distinction explains both an exact shortcut and a limit on compressing it. [Gluing and rank](paper/operators.tex) · [Recursive polymer](paper/hierarchy.tex) · [Time and length](paper/clocks.tex)

| A second prospective test | Result |
| --- | --- |
| [Can one loop gas predict three others?](FOLLOWUP.md) | On a new doubling from 20 to 40, the maximum ratio discrepancy from the frozen forecast was 0.040% at the specified numerical setting and 0.0564% at higher precision. The tensor approximation has no proved truncation bound. [Scores](results/doubling_scores.csv) · [Sensitivity](results/doubling_precision.csv) |
| [Can three children and six give the same critical curve?](output/pdf/critical-laws.pdf) | An exact calculation from local activation tables predicts a fourth-root law in both trees. At 1,048,576 updates, all 18 scaled responses were within 0.45% of the nine common predictions. [Forecast record](https://github.com/nazeeh111/open-mathematics/blob/cb3570eea00a3dc2a2be9ba965e380a9e887c7fc/problems/critical-transport/FOLLOWUP.md) · [Bounds](results/flow_scores.csv) |
| Can four local measurements locate polymer transitions? | Three magnetic correlations and a killed return, together with the wiring, determine the effective weights in a recursive family. All 69 rational comparisons agree on graphs up to 2,187 sites. [First set](results/sensor_check.csv) · [Changed wiring](results/aligned_check.csv) |
| When do microscopic details remain visible? | Two return measurements enter a finite-volume magnet in dimensions three through five. The first surviving correction changes with dimension. [Derivation](paper/sphere.tex) · [276 interval checks](results/sphere_certificate.csv) |

The second set of public forecasts followed exploratory work on other sizes. Protocols identify which predictions were prospective, which analyses used previous outcomes and which calculations were precision checks. [Experiment guide](verification.md)

## The same couplings, 3,344 times the width

[**Try the 48-seam experiment**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Seams.html) · [Read the 21-page paper](output/pdf/layered-magnets.pdf) · [Run the short rational calculation](src/forty_eight.py)

Take a honeycomb Ising strip with alternating strong and weak couplings between its rows. Put a spin at the lower edge and measure its correlation with each spin along the upper edge. Divide by the sum to get a distribution of horizontal position. Its standard deviation is the width.

![Alternating strong and weak seams compared with 24 strong followed by 24 weak. The relative response width rises steeply after the central 24 seams are rearranged. The total correlation remains the square root of five.](media/sorted-seams.png)

In the model above, sorting **48 of the 16,777,216 seams** multiplies the width by **3,344.37**. The total correlation remains exactly $\sqrt5$. The calculation uses exact fractions. No column with millions of spins has to be enumerated. Download [Seams.html](Seams.html) to change the size and the ordering yourself.

Why does changing so little matter? A walk through an alternating pattern can approach the exit without crossing a long unfavorable stretch. Put the stronger seams together and the walker can spend a very long time going back and forth. Each extra move contributes to its horizontal spread. In this family a contiguous change of order becomes relevant around the logarithm of the number of rows. The paper derives that threshold, identifies the possible limiting profiles and gives a construction for a prescribed list of surviving scales.

## A walk predicts a magnet

On a straight infinite strip, let a walk try one of three directions with equal probability. At the lower boundary, record where it tries to leave. At a rejected upper exit, let it stay with probability 2/3 or move one boundary site left or right with probability 1/6 each. Multiply the probability of a specified lower exit by $\sqrt3$. Across 220 pairs this [prediction of the free Ising correlation](STRIP.md) agreed with independent spin sums to within $1.2\cdot10^{-15}$.

**What failed for the polymer?** We [committed the next predictions](https://github.com/nazeeh111/open-mathematics/blob/05bfd72775131193b55faf504ecaba38e42ce263/problems/critical-transport/STRIP.md) before counting the new polymer bridges. At 12 rows the mean square of the slope was 0.78504 for whole bridges and 5.31691 for the pieces between single crossings. The combined rule missed the 5% target with a worst error of 5.3624%. The walk alone did better at 2.6867%. The measured ratio of the two moments rose from 4.1675 at two rows to 6.9090 at sixteen. The continuum value of seven motivates this comparison. [Enclosures](results/strip_bounds.csv) · [Scores](results/strip_scores.csv)

**Eleven walk readings predicted 72 magnetic responses.** We [recorded the forecasts publicly](https://github.com/nazeeh111/open-mathematics/blob/a316cd7a59a327d314508e7ae4f5e4b245193c4d/problems/critical-transport/LAYERS.md) before the spin calculation. The hidden variables were six row couplings and five seam couplings. After exact reconstruction, the forecasts covered two-spin correlations and four-spin covariances, even after adding a row or weakening a seam. The separate spin calculation bounds every absolute error in the published decimals by $4.509\cdot10^{-15}$. The walk inputs were synthetic and exact. The reconstruction can be ill-conditioned with noise.

[Read the test](LAYERS.md) · [All forecasts](results/layer_predictions.csv) · [Certified intervals](results/layer_bounds.csv) · [Independent integer calculation](src/layer_certificate.py) · [Show the answers one at a time](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Seams.html)

## What the three powers would mean

Let $R_0$ be the probability of polymer avoidance. In a simply connected domain with two fixed, regular boundary points, let $Q$ be the ratio of boundary excursion kernels after and before cutting out the obstacle. It measures how the geometry changes the intensity of excursions between the two ends.

$$
R_0^8,\qquad R_w^5,\qquad R_1^{10}\quad\longrightarrow\quad Q^5.
$$

**The polymer part of this statement remains conditional.** The report derives the walk and magnet limits for the stated regular approximations. It gives two sufficient conditions for the polymer, including a reduction to cancellation of an oscillating winding sum under explicit finite-estimate inputs. The crosscut argument addresses traversal order under those assumptions. Proving the required cancellation for the needed family of polygons remains an open step.

At a microscopic wall, some deletions cost exactly zero for the magnet and the polymer while carrying a limiting fraction $(3-\sqrt3)/6$ of the walk's logarithmic response. Even if a macroscopic identity holds, an argument that demands agreement at each deletion can fail. [Local identities and moving wall](paper/defects.tex) · [Measurements](results/wall_summary.csv)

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
