# Predicting 8,001 pairs of polymer crossings

A long molecule enters a strip at a fixed point on the bottom and exits anywhere on the top. Draw two distinct interior levels uniformly before looking at the path. Keep a trial when the path crosses **each** level just once. Where are the two levels in those trials?

A magnet and a killed random walk assigned probabilities to all **8,001** pairs in a 128-row strip. The forecast used no fitted polymer measurements. The [prediction, formula and score threshold](https://github.com/nazeeh111/open-mathematics/blob/304b98e705c8c7f6c9a63beee734c52cd9af0030/problems/critical-transport/notes/levels-protocol.md) were public before the large-strip calculation.

**A question with a simple answer.** Among successful pairs, how often is one level in the bottom quarter and the other in the top quarter? The forecast gave **14.50554%**. The independent polymer calculation gave **14.47221%**. About 24.32% of the original trials are retained.

[Check every prediction](results/level_forecasts.csv) · [Polymer answers with bounds](results/level_law.csv) · [All five scores](results/level_scores.csv) · [128 crossing masses](results/level_masses.csv)

[**Download the interactive experiment**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/Levels.html) and open it locally. Choose any two thresholds and try to find a bigger discrepancy. The lab includes 24 illustrative paths, an experiment with two uniform heights and a coin-toss predictor for the largest gap. No network connection is needed after download.

![A drawn honeycomb walk has a piece between 16 and 22. The three-gap calculation predicts 14.50554 percent for the two outer quarters, against 14.47221 percent measured.](media/strip-prediction.png)

## Which measurement worked best?

Each entry is the greatest possible absolute error, in **percentage points**, over any collection of successful pairs. Smaller is better. This is 100 times the total variation distance. Taking all pairs where the prediction exceeds the answer realizes that maximum.

| Prediction | 32 rows · 465 pairs | 64 rows · 1,953 pairs | 128 rows · 8,001 pairs |
|---|---:|---:|---:|
| Magnet and walk, primary | 0.51384 | 0.43742 | 0.33962 |
| Walk only | **0.17474** | **0.18658** | **0.16682** |
| Magnet only | 0.79980 | 0.64631 | 0.48115 |
| Two totals | 0.32406 | 0.28686 | 0.23086 |
| Power law | 2.21694 | 1.94494 | 1.56039 |

The primary target was below **0.5** percentage points at 128 rows. It passed. **The ordinary walk alone did better** at every tested size. The rows of this table share the same polymer calculation. They are related comparisons.

## Why three short calculations replace one large count

Two successful levels divide a path into three independent strip crossings once we translate their starting points. A piece can finish anywhere along its top. If $B_h$ is the total critical weight of all crossings of an infinite strip of height $h$, a pair $0<i<j<N$ gets weight

$$
B_i B_{j-i} B_{N-j}.
$$

Divide by the sum over all pairs. If you pick the successful levels *after* drawing a path, paths with many possible pairs lose the extra weight that comes from conditioning. That changes the question.

The forecast makes the same calculation with $M_h$ in place of $B_h$. Measure the free-boundary spin correlation $S_h(t)$ across the strip at horizontal offset $t$, and the probability $G_h(t)$ for a walk to exit at that offset through the opposite boundary. Then use

$$
M_h=\sum_t S_h(t)^{3/4}G_h(t)^{1/4}.
$$

Any common calibration factor cancels on normalization. The walk-only control uses $\sum_t G_h(t)^{5/8}$. [All five rules and computational conventions](notes/levels-protocol.md) · [Input weights](results/level_kernels.csv) · [Frozen program](src/levels_predict.py)

## Reproduce the score

Run in this directory using Python 3.12 or later. The scoring and polymer programs use only the standard library. The first two commands need no large calculation. The last two recompute the infinite-strip masses from the finite projection of [Critical honeycomb chords with prescribed boundary endpoints, equation (5.2)](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf). The 128-row run is substantially slower.

```sh
python3 -B src/levels_score.py | diff - results/level_scores.csv
python3 -B src/levels_score.py --law | diff - results/level_law.csv
python3 -B src/levels_measure.py 16 700 | diff - <(head -17 results/level_masses.csv)
python3 -B src/levels_measure.py 128 | diff - results/level_masses.csv
```

Use Bash or Zsh for the short comparison. The published probabilities are rounded outwards. The [scorer](src/levels_score.py) checks the four frozen files by checksum, renormalizes the submitted decimals exactly and propagates the polymer bounds with integers. [Positive transfers](results/strip_bounds.csv) at all 16 smaller heights contain the new intervals. A second calculation using the [arch derivative](results/angle_mass.csv) agrees where the two tables overlap. The scoring bounds are for the submitted prediction, including its numerical rounding. The FFT used to prepare the predictions has a grid-doubling diagnostic, with no rigorous truncation certificate claimed.

## What does one in seven mean?

Here is a different way to sample the strip. Draw two independent continuous heights, with no retention rule. How often does **no** singly crossed level lie between them? This is the chance that the heights share a single irreducible piece. The proposed limiting answer is **one in seven**, about 14.286%.

| Rows | Mean number of pieces | Probability of sharing a piece |
|---:|---:|---:|
| 16 | 11.719 | 16.6803% |
| 32 | 20.487 | 14.7806% |
| 64 | 35.339 | 14.0972% |
| 128 | 60.409 | 13.9253% |

The finite values pass below the proposed limit. Monotone extrapolation from small widths would be misleading. [All 128 results](results/level_gaps.csv) · [Renewal calculation with error bounds](src/gap_law.py)

## What this establishes

These are computations in mathematical models. No physical laboratory experiment or external blinding was involved. Smaller bridges through 16 rows and other observables were known when the prediction was made. Each marked level can have any horizontal location and the terminal port is free. A fixed pair of boundary endpoints with a boundary obstacle is a separate, harder question.

[The strip theorems](STRIP-LIMITS.md) · [Return to the study](README.md)
