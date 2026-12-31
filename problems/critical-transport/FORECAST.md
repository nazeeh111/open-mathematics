# Can two random walks and a magnet predict a polymer's detour?

**Prospective record for the two interior points.** The polymer runs from bottom to top through a 31 by 32 honeycomb rectangle. Put two points across its middle. Usually the polymer crosses between the points or goes around both on one side. Can it double back so far that the left point ends up on the right of the polymer and the right point on its left?

The prediction is **1.2024%** for that reversal in the primary centered experiment. The two points lie in the faces at $(10,15)$ and $(20,15)$ in the brick coordinates below. The forecast comprises all four side outcomes, split further by the eight boundary regions the polymer visits. It gives 1,024 weights in each of 27 experiments.

| Outcome in the uncut primary box | Forecast |
| --- | ---: |
| Both points on the left of the polymer | 23.8678% |
| Only the first point on its right, the reversal | 1.2024% |
| Only the second point on its right | 51.0620% |
| Both points on its right | 23.8678% |

### What is being predicted

Each self-avoiding path of length $m$ has weight $(2+\sqrt{2})^{-m/2}$. Horizontal neighbors are joined, with an upward edge from $(x,y)$ when $x+y$ is even. The endpoints have column $2k-1$ at the bottom and $2k-1+2j$ at the top, for $j=-1,0,1$. The side test counts the parity of intersections with a ray from a face to the left. The [scoring rules and geometric controls](notes/sides-protocol.md) and the [eight-region definitions](notes/words-protocol.md) fix the experiment.

The eight visit bits alone were measured in an earlier study. The new targets are the side bits and their joint distribution with those visits. We fixed these predictions locally before computing those targets. This record lets readers compare files across commits. It cannot independently verify what anyone knew at the time.

### How to read the data

In [the prediction table](results/side_forecasts.csv) select `k=8`, `shift=0`, `pair=primary`. There are two uses of `mask`. In the first part it specifies deleted regions. In the last eight columns it specifies visited regions. Bit zero is the first region.

- `u,v` are right-arc exit probabilities of a killed triangular walk from the two complete faces. `green` is its Green function between them. `sigma,rho` are the inferred conformal separation squared and predicted side correlation.
- `p,q,both` give probabilities of the first, second or both points lying on the right, conditional on missing the deletions. The uncut row is `mask=0`. Subtract `both` from `p` for the reversal.
- `avoid` uses the [previously fixed magnetic and honeycomb walk rule](results/word_forecasts.csv). For each of the four side outcomes multiply the conditional probability by `avoid`, then invert over the subsets of deleted regions. The resulting `joint0` through `joint3` are the forecasts for exactly those visits and that side outcome. The `separate` columns impose conditional independence before inversion. Signed entries are kept.

The side formula comes from Simmons and Cardy's prediction proved by Beliaev and Johansson Viklund. The continuum prediction connects Pearson correlation to the Green function without using the endpoint positions. The finite meshes, shape deletions and joint inversion test how far this survives discretization. [Two-point formula, Theorem 2.1](https://arxiv.org/abs/1012.5206) · [Chordal restriction](https://arxiv.org/abs/math/0209343)

### Verify or regenerate the forecasts

Run from this directory with Python 3.11 or later, NumPy and SciPy. The first command checks the stored files. The second computes the two-point predictions using only the stored magnet and walk forecasts. Redirect to a separate file to preserve the original. Floating-point last digits may depend on the solver.

```sh
shasum -a 256 -c results/words.sha256 results/sides.sha256
python3 -B src/side_predict.py > side-recalculation.csv
```

To regenerate the magnet and honeycomb walk table as well, compile the independent magnetic parity check and run the predictor.

```sh
mkdir -p build
clang++ -std=c++17 -O3 -ffp-contract=off src/parity.cpp -o build/parity
python3 -B src/word_predict.py > word-recalculation.csv
```
