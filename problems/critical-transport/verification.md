# Checking the critical transport study

The shortest check uses only Python 3.11 or later. For the newest paper see [Strip limits](#strip-limits). Download [the complete folder as a ZIP](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/critical-transport/critical-transport.zip), unpack it and run the commands below in `critical-transport`. For a checkout of Open Mathematics, use `problems/critical-transport`. Keep assertions enabled.

```sh
python3 -B src/forty_eight.py
python3 -B src/layer_check.py
python3 -B src/check_words.py
python3 -B src/check_sides.py
python3 -B src/check_flow.py
python3 -B src/check_doubling.py
make stored
```

The first script verifies two exact rational variances in a 16,777,217-row system. The second compares all 72 published predictions with spin bounds. The third checks how the predicted visit probabilities sum over events. It adds the probabilities of the disjoint patterns directly and checks every one of the 3,072 records. It also reads the integer bounds. The fourth recomputes the scores from the visit and side tables, including every conditional correlation, re-evaluates the 152 bounds from the dyadic seam weights and checks all the examples used in the lab. The last two check the critical laws and the loop comparison. `make stored` runs these checks, checksums, scheduled case counts and additional consistency tests. These commands use archived inputs. To recompute the inputs themselves, see below.

## A self-contained obstruction

Run `make position` or `python3 -B src/position_obstruction.py`. Only the standard library is needed. This is also part of `make audit`. The [four-site proof](POSITION.md) explains why the integral calculation certifies the unweighted commutator for arbitrary nonzero spectral parameter, and why two rank lower bounds yield an exact contradiction over the complex numbers. The expected ranks are 38 for the independent null directions, 239 for the derivative map and 240 with the prescribed derivative adjoined. The obstruction is restricted to the family defined there.

## Numbers to check first

| Question | Where to look | Expected result |
| --- | --- | --- |
| How accurate was the public strip prediction? | [Pair scores](results/level_scores.csv), row `128,blend` | Total variation 0.00339615622036, or 0.33962 percentage points. The walk alone was closer. |
| How accurate is the entire visit distribution? | [Scores](results/word_scores.csv), row `8,0,joint` | 0.0047981997 half the sum of absolute errors. The 57 patterns with positive forecast excess attain this discrepancy. |
| How well was the reversal predicted? | [Uncut side laws](results/side_laws.csv), row `8,0,primary,1` | 1.202365% forecast, 1.292194% counted. The two predicted marginal probabilities give 6.285146% if treated as independent. |
| What question breaks the forecast? | [Two-obstacle certificate](results/side_obstruction.json), `center_mixed` divided by `den` | The predicted mass of visiting both regions 4 and 6 with both probes on the right is −0.0020570. The counted value is +0.0065186. Shifting the upper port one place left defeats every blend in the stated interval. |

The probabilities use the exact finite domains specified in the protocols. In the eight-region table **mask zero means no deleted sites** in an avoidance column and **no regions visited** in a pattern column. The bits run from zero in the code. Region numbers in the figures start at one. For the side test add one for the first point on the right and two for the second point on the right. Code 1 is reversal. The two-point prediction's correlation uses only the walk on complete faces. The magnet and the walk on honeycomb vertices enter the joint forecast through avoidance.

## Prediction history

- The [single-cut protocol](notes/protocol.md) and [eight-region protocol](notes/words-protocol.md) fixed their formulas before their respective target runs. The latter followed observation of other polymer experiments. The first measurements were local. A checksum detects changes but cannot prove chronology.
- The repository records [the side forecast](https://github.com/nazeeh111/open-mathematics/tree/b173485df7ea9e14c3ecb2af93b1cb1702a5976a/problems/critical-transport) separately from the later measurements. At that point the earlier visit counts were known. The new targets were the two side bits and their dependence on the visit bits.
- The archive also separates [three new loop weights and two activation models](https://github.com/nazeeh111/open-mathematics/tree/cb3570eea00a3dc2a2be9ba965e380a9e887c7fc/problems/critical-transport) from their scores. The reference-loop correction was suggested by [an earlier study](notes/rim-protocol.md). The cap-256 study and the higher-order tree correction were undertaken after those outcomes.
- The [angular learner](notes/learning-protocol.md) used earlier polymer measurements. The [second test](notes/diverse-protocol.md) also followed the first learner's failure. They are separated from the no-fit formulas. Parameter searches and choices of obstruction witnesses are exploratory. Proofs of their signs use the fixed witnesses.

The data are calculations on mathematical models. This project makes no claim of physical laboratory measurements, external blinding or third-party timestamp certification.

## Recompute on a Mac

The reference runs used Apple Clang in C++17 mode, Python 3.12.16 with NumPy 2.5.5 and SciPy 1.18.1, and Node 24.14.0. The C++ interval programs require compiler support for 128-bit integers. The Makefile sets the numerical libraries to one thread. Use an environment of your choice. This example keeps its files out of the recorded results.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
make test PYTHON=.venv/bin/python
make audit PYTHON=.venv/bin/python
```

The test and audit targets compile the transfer programs and use fresh calculations on small graphs, with the latter also checking the precision runs. Both exercise the packaged lab. The following focused targets allow a deeper independent replay.

| Command | What it computes |
| --- | --- |
| `make layers PYTHON=.venv/bin/python` | Repeat the eleven readings, inverse reconstruction, the integer certificate on 36 pairs and 36 covariances, the reorderings and the scalar 48-seam proof. |
| `make bridges PYTHON=.venv/bin/python` | Test the spin formula against the classical transfer and check the infinite-strip bridge bounds, the direct path tests and the height-only variance ratios. |
| `make patterns` | Rebuild the event-error calculation from raw probability tables using standard Python. |
| `make signs` | Re-evaluate the interval witnesses through 13 tests and the exact algebra for the sharp four-point bound. |
| `make integer PYTHON=.venv/bin/python` | Regenerate the integer seam transfer and all chart inequalities, then prove the two-obstacle obstruction by parity, Green residuals and rational function bounds. |
| `make dynamics PYTHON=.venv/bin/python` | Recompute the symbolic reduction, integral enclosures, all 72 deep iterations and jump bounds. |
| `make lab PYTHON=.venv/bin/python` | Rebuild the offline lab and exercise its controls and stored data. |
| `make paper PYTHON=.venv/bin/python` | Rebuild the lab, vector figures, GitHub images and PDFs, and run the PDF structure and rendering checks. |

For papers, add `pdflatex` with the packages listed in [style.tex](paper/style.tex), and Poppler's `pdftoppm`. Python graphics packages are listed in [requirements.txt](requirements.txt). `PDF_PYTHON` may point to a separate interpreter. The final PDF files are included. The optional [graphics inspection script](lab/art.mjs) uses the Node packages `@napi-rs/canvas` and `sharp`. Ordinary lab use and `node lab/test.mjs` require neither package. The JavaScript tests use real packaged handlers and data in a simulated document. Separate native rasterization checks the actual canvas and SVG drawing commands. This is not an end-to-end browser layout test.

### Rebuild data without modifying the archive

```sh
.venv/bin/python -B src/replay.py trial --through core
.venv/bin/python -B src/replay.py trial --resume --through sides
```

The independent strip studies have a separate replay via `.venv/bin/python -B src/replay.py striptrial --through strips`. This includes the optional width 16 calculation. Its runtime is much higher than `make bridges`.

The replay makes a separate `replays/trial` directory. It copies source and job definitions, compiles locally, saves stage logs and checks the files of completed stages before resuming. It never needs to read the archived numerical results to generate predictions. Regenerated forecast hashes describe that new run. Use a different name after changing inputs. A process interrupted during an unsealed stage leaves its work available for inspection. The short checks above are preferable for a first visit.

| Cumulative stage | Additional scope |
| --- | --- |
| `core` | Recursive graphs, clocks, sphere, boundary order, activation laws, coupling check and bridge quadrature |
| `signs` | Search and verify finite restriction witnesses |
| `words` | Predict, count and independently check the eight-region experiment |
| `sides` | Predict and count the two topological bits, regenerate integer bounds and conditional examples |
| `exact` | Original polymer and loop transfers, wall, strips, angular measurements, learning and occupation fields |
| `large` | Compressed tensors, triangular sweeps, nested-loop statistics, the first and second boundary studies, lab |
| `precision` | Higher retained-state counts and the separate precision comparisons |

The upper stages are research runs. Allow several GB of RAM and potentially many hours or days for all tensor sweeps. High caps change numerical error and cost. The default is `core`. The two new loop studies can separately resume completed profiles in a replay using [doubling_measure.py](src/doubling_measure.py) with `--partial` and the same `--high` choice. Answer files in the distribution remain immutable inputs to the shorter checks.

The transfer uses positive sums where possible. Floating-point library choices, tie ordering in singular value decompositions and sampled path choices can change low digits. Some raw records include elapsed seconds. Do not require byte equality of timing fields or cross-platform floating arithmetic. The proof checks based entirely on integers are much stricter.

## Infinite strips

The two standalone papers on [layered magnets](output/pdf/layered-magnets.pdf) and [lattice bridges](output/pdf/lattice-bridges.pdf) give proofs and error estimates. The [walk and spin check](src/check_strip.py) compares two tridiagonal walk inverses to a recurrence and the predicted magnetic profile to a separate transfer of spin configurations. The [bridge forecasts](STRIP.md) use the height-one geometric sum for the single normalization of each rule. [All incoming weights](results/strip_raw.csv), [bounds](results/strip_bounds.csv) and [scores](results/strip_scores.csv) are included. The score columns are fractions. Multiply by 100 for percent. A positive signed error means an overprediction.

```sh
make build/bridge_strip
.venv/bin/python -B src/check_strip.py
.venv/bin/python -B src/strip_check_paths.py
.venv/bin/python -B src/strip_bounds.py | diff - results/strip_bounds.csv
.venv/bin/python -B src/strip_score.py | diff - results/strip_scores.csv
build/bridge_strip 1 12 > build/primary.csv
.venv/bin/python -B src/strip_bounds.py build/primary.csv
```

For all optional rows use `build/bridge_strip 1 16`. The transfer enumerates partial planar pairings. At sixteen rows it uses 1,503,312 states in the single open strand sector. The bounds use positive floating operations with binary64 rounding to nearest and contraction disabled, followed by rational arithmetic. Two componentwise geometric bounds cover arbitrarily long paths outside the central columns and arbitrarily distant endpoints. A separate enumeration checks 54 finite rectangles with 86,029 paths and three impossible crossings.

The [layered magnet experiment](LAYERS.md) has its own input and prediction record. Run `python3 -B src/layer_walk.py` to regenerate the eleven rational inputs and `.venv/bin/python -B src/layer_predict.py` to recover the parameters and compute the forecast from the stored readings.

For the layered study, [the public forecast](https://github.com/nazeeh111/open-mathematics/blob/a316cd7a59a327d314508e7ae4f5e4b245193c4d/problems/critical-transport/LAYERS.md) predates these two calculations. [One method](src/layer_measure.py) inserts every spin into a conventional numerical transfer matrix, then subtracts the correct products for a covariance. [The certificate](src/layer_certificate.py) bounds the infinite environment using only integer operations and rational inequalities. It takes a trial positive vector and verifies a quantitative Perron bound. Neither uses the forecast to calculate the magnet. The small discrepancies in [the numerical scores](results/layer_scores.csv) differ from the guaranteed bounds against [the integer intervals](results/layer_bounds.csv) because the first comparison rounds the spin calculation as well.

```sh
python3 -B src/layer_certificate.py | diff - results/layer_bounds.csv
python3 -B src/layer_check.py
python3 -B src/forty_eight.py
python3 -B src/seams.py
node lab/test_seams.mjs
```

The second offline viewer uses exact fractions for the two variances. The displayed width is a rounded square root. The graph and 72 reveals use the same formulas and data as the paper. Its tests exercise all 425 combinations of strip and block sizes plus every reveal and a comparison to row-by-row integer iteration at smaller sizes. Run `node lab/test_seams.mjs --images` with the optional graphics package `sharp` to rasterize the actual diagrams.

Two clean source replays on the research Mac returned 48 files through `sides` and 11 files through `strips`, each byte-identical to the corresponding archived file. The original archive was also extracted and its audit run. These are same-machine checks. The more expensive tensor stages were computed separately, without a second complete cold run of every tensor job.

## Strip limits

The [reader’s guide](STRIP-LIMITS.md) connects the tests to the [strip paper](output/pdf/strip-universality.pdf). The headline test compares the maximum error over any event built from two successful probes. The earlier test of lateral variances and the eight-region experiment answer different questions.

```sh
python3 -B src/check_levels.py
make levels PYTHON=.venv/bin/python
.venv/bin/python -B src/replay.py strip-check --through levels-small
```

The first command uses the standard library to verify the frozen inputs, reproduce the submitted scores with outward bounds and check small regular and tilted strips by new polynomial calculations. It also rebuilds the one-dimensional walk predictions and enumerates 65,536 ordered lists of gaps in the two 16-row tests. The second additionally checks the magnet and walk with a second transform recurrence and exercises the controls in `Levels.html`. The Node tests evaluate the actual script with simulated document elements. They do not constitute browser compatibility testing.

The third command builds a new directory under `replays`. It regenerates both magnetic and walk input tables, the binomial forecasts and 40 selected checks, with no polymer measurements copied from the recorded tables. It also keeps the submitted forecast decimals for scoring. Compare `new_forecasts.csv` with `results/level_forecasts.csv` and `regular_sample.csv` with the first 16 rows of `results/level_masses.csv`. Different floating-point libraries can change the last digits of regenerated input weights.

To check the largest regular crossing mass by a second formula, run this from the project root. It differentiates the arch polynomial at a flat row. The main calculation used an oblique projection. Both use the same integer interval primitives. This slower check compares one height with the stored intervals and does not repeat all the intermediate heights.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from angle_mass import calculate
from fractions import Fraction
from csv import DictReader
m, B = calculate([60] * 128, 2784)
for path, size, prefix, pair in [
    ('arch_series', 'rows', '', m), ('level_masses', 'height', 'B_', B)
]:
    with open('results/' + path + '.csv') as f:
        row = next(r for r in DictReader(f) if int(r[size]) == 128)
    lo, hi = [Fraction(row[prefix + k]) for k in ('lo', 'hi')]
    assert lo <= pair[0] <= pair[1] <= hi
    print(path, 'enclosed')
PY
```

For the complete computation, use a separate name with `--through levels`. This runs all new strip computations in dependency order, including the 16-row transfer, 256-row moment, the two systems of equations for the equal-height experiment, all four differences through 128 and the independently measured distributions of the largest gap. The largest integer and direct-state computations take substantially longer than the small tests. A completed stage is checked against a digest on `--resume`. A stage interrupted inside its linear solve must be recomputed. The short test and full run use different schedules, so use different directory names.

| Record before the test | Calculation | Results |
|---|---|---|
| [Arches](https://github.com/nazeeh111/open-mathematics/blob/8b667a75200b5d9d542a0149ce8e64bff3a18bf7/problems/critical-transport/notes/arch-protocol.md) | [Return polynomial](src/arch_poly.py), [direct paths](src/arch_paths.cpp) | [Intervals](results/arch_moments.csv), [forecasts and errors](results/arch_scores.csv), [four differences](results/arch_differences.csv) |
| [Successful pairs](https://github.com/nazeeh111/open-mathematics/blob/304b98e705c8c7f6c9a63beee734c52cd9af0030/problems/critical-transport/notes/levels-protocol.md) | [Frozen predictor](src/levels_predict.py), [nested projection](src/levels_measure.py), [scorer](src/levels_score.py) | [8,001 primary and 2,418 smaller pairs](results/level_law.csv), [all five rules](results/level_scores.csv), [gap statistics](results/level_gaps.csv) |
| [Rhombic strips](https://github.com/nazeeh111/open-mathematics/blob/7e09958c1e702a84c6d5b77d5d767b8b6b610782/problems/critical-transport/notes/angle-mass-protocol.md) | [Flat derivative](src/angle_mass.py), [independent transfer](src/angle_direct.py) | [Masses](results/angle_mass.csv), [scores](results/angle_scores.csv) |
| [Adjacent ports](https://github.com/nazeeh111/open-mathematics/blob/0e98e55166c2af30074c9c62a0697f3ba613950d/problems/critical-transport/notes/neighbors-protocol.md) | [Two derivatives](src/neighbors.py), [positive two-path transfer](src/neighbors_direct.py) | [Intervals](results/neighbors.csv), [two misses and the correction](results/neighbors_scores.csv) |
| [Angular harmonics](https://github.com/nazeeh111/open-mathematics/blob/9b962feda7d49dbd6d758c8fe280931cd0763ec0/problems/critical-transport/notes/harmonics-protocol.md) | [Arch method](src/harmonics.py), [separated interpolation](src/harmonic_dual.py), [symbolic check](src/scalar_check.py) | [60 places](results/harmonics.csv), [40 places](results/harmonic_dual.csv), [differences](results/harmonic_scores.csv) |
| [Four polymers](https://github.com/nazeeh111/open-mathematics/blob/9cec857d13c302a926e351e21059d5836f84db5a/problems/critical-transport/notes/replicas-protocol.md) | [Two ways to locate a common mark](src/replicas.py) | [36 settings](results/replicas.csv), [four tests](results/replica_scores.csv) |
| [Widest piece](https://github.com/nazeeh111/open-mathematics/blob/f9308bd1fcb9a6d24eea2d50898202fb397b4f1d/problems/critical-transport/notes/root-walk-protocol.md) | [Only binomial coefficients](src/root_predict.py), [polymer measurement](src/root_measure.py) | [488 forecasts](results/root_forecasts.csv), [measured probabilities](results/root_measured.csv), [three passes and two misses](results/root_scores.csv) |

The last two protocols specify new observables calculated from already known single-bridge masses. Only the archived predictions and their stated thresholds are prospective. The small direct transfers for angle and two-source cases are numerical cross-checks. The positive regular arch transfer has two tail bounds under the same floating-point assumptions as the bridge transfer. The integer linear systems and rational scores make different arithmetic assumptions, detailed in [the paper](paper/edge_test.tex). The two independent scalar computations share finite theoretical inputs.

## Evidence map

| Result family | Main sources | Inputs and outputs |
| --- | --- | --- |
| Powers, ordered boundaries and obstacles | [Lattice equations](paper/planar.tex), [switches and wall](paper/defects.tex), [counting method](paper/numerics.tex) | [Forecasts](results/forecasts.csv), [new shapes](results/holdout_forecasts.csv), [77 tests](results/comparison.csv), [certificates](results/certificates.csv) |
| Endpoint and winding tests | [Linear reduction](paper/response.tex), [finite estimates used](paper/ports.tex), [two-crosscut proof](paper/paired.tex) | [Triangle sums](results/triangle.csv), [precision](results/tri_precision.csv) |
| Single-crossing and renewal laws | [Opening calculation](paper/wall_windows.tex), [bridge transform](paper/bridge.tex), [conditional comparison](paper/bridgefixed.tex) | [Inversion and tail check](results/bridge_slope.csv) |
| Visit words | [Joint positive transfer](src/words.cpp), [deletion transfer](src/avoid_all.cpp), [error accounting](paper/words.tex) | [All forecasts](results/word_forecasts.csv), [all counts](results/words.csv), [independent intervals](results/word_positive.csv), [small signs](results/word_certificate.csv) |
| Topology and length | [Public experiment](FORECAST.md), [side proof](paper/sides.tex), [occupation argument](paper/side_length.tex) | [Raw signed forecasts](results/side_forecasts.csv), [positive counts](results/sides.csv), [correlations](results/side_correlations.csv), [dyadics](results/seam.csv) |
| Restrictions and graph inequalities | [Sign recursion](paper/ward.tex), [four points](paper/four.tex), [outerplane comparison](paper/outer.tex) | [Negative witnesses](results/ward_bounds.csv), [exact four-point check](results/ward_four.json), [network enumeration](results/outer.csv), [thresholds](results/sharp.json) |
| Conformal nesting fields | [Gaussian argument](paper/gaussian.tex), [inverse theorem](paper/spatial.tex), [boundary law](paper/sharp_boundary.tex) | [Collisions](results/collisions.csv), [pressure tests](results/pressure_doublings.csv), [height precision](results/height_precision.csv) |
| Loop profiles | [Exposed edge derivation](paper/rim.tex), [new forecasts](FOLLOWUP.md) | [Positive transfer](results/rim_positive.csv), [50 profiles](results/rim_scores.csv), [three targets](results/doubling_scores.csv), [higher cap](results/doubling_precision.csv) |
| Recursive polymers and clocks | [Recursive system](paper/hierarchy.tex), [time laws](paper/clocks.tex) | [Local sensors](results/sensors.json), [first wiring](results/sensor_check.csv), [changed wiring](results/aligned_check.csv), [clock bounds](results/clock_modes.json) |
| Higher dimensions and dynamics | [Mean spherical magnet](paper/sphere.tex), [irreversible examples](paper/outlook.tex) | [Sphere enclosure](results/sphere_certificate.csv), [finite checks](results/sphere_scores.csv) |
| Constructive algorithms and their limits | [Reduction](paper/normal.tex), [two types](paper/flow.tex), [undecidability](paper/limits.tex) | [Reduced polynomials](results/flow_laws.json), [72 comparisons](results/flow_scores.csv), [jump certificate](results/flow_jump.json), [two colors](results/coupled.csv) |

## Limits of the checks

- The transfer sums all admissible configurations at the stated finite sizes. It uses floating arithmetic unless explicitly identified as integer or rational. The eight-probe error enclosures assume the IEEE behavior specified in the paper. The dyadic seam proof and the negative two-obstacle result use integer comparisons. The latter uses sparse floating solves only to propose vectors and checks residuals with integers.
- Larger signed tensor contractions have no proved bound on accumulated truncation error. Increasing the cap provides a sensitivity test. In one height calculation the sign of the excess kurtosis changed. The absolute boundary amplitude prediction at loop weight two missed by more than 10% even though the normalized profiles were close.
- Earlier proof checks covered selected sections, including the continuum Gaussian and bounded-label arguments, the spherical comparison and an earlier version of the boundary inequalities. The ordered-crosscut argument, bridge transform, side-and-length calculation, symbolic activation results, new strip paper and position obstruction lack a separate independent reading. Numerical reproducibility is distinct from proof review. These manuscripts have no external peer review or formal verification.
- The continuum statements rely on the cited SLE and CLE constructions and estimates. The endpoint theorem treats specified preprint estimates as hypotheses. A phase diagram for arbitrary physical systems and the unrestricted planar scaling limits are outside the proved results.

[Return to the study](README.md) · [Source references](paper/references.tex) · [File checksums](SHA256SUMS)
