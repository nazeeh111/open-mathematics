# Reproduction guide

Run commands from the directory containing this file. Use a checkout with the complete certificate tree. The searches, regeneration of numerical inputs and simulations require NumPy and SciPy. The integer and interval verifiers use Python 3.11 or later and the standard library, with an optional C++17 accelerator. The compressed Paley replay at 37 uses C++17. There is no external optimization service or model to call.

## Start with a small replay

```sh
python3 -B -O replay.py quick
python3 -B -O replay.py rates
python3 -B -O four/verify.py
```

The first command tests examples from each family, including the two implementations on all 35 bases in dimension four. The second checks the two limiting rates with outward rounding and rational inequalities over the full parameter ranges. The third verifies the global seven-measurement optimum by regenerating the normalized signs and checking each polynomial root and comparison. Expect the unique winning orbit to be class 6.

## Trade two sensors

~~~sh
mkdir -p .runs
python3 -B -O opposite/middle.py orbits/unit/random-7.json .runs/swap.json --anchor 0
python3 -B -O opposite/check_middle.py orbits/unit/random-7.json .runs/swap.json
python3 -B -O figures/exchange.py --check
python3 -B -O replay.py opposite
~~~

The files count from zero. The figure counts from one. These checks cover the selected swap, a certificate of optimal gain ratios and the example separating the tests. See [the guide](opposite/) to test another sensor or choose comparisons before seeing the array.

## Reconstruct from rounded readings

~~~sh
python3 -B -O quantized/compare.py
python3 -B -O replay.py quantized
python3 -B -O replay.py quantized-noise
~~~

The first two use exact inequalities with rational or integer endpoints. The last is a numerical replay with NumPy and SciPy. It uses 16,384 signals, three grid resolutions and two noise settings. [Fit a new design, test a threshold or run a decoder](quantized/)

## Prescribe the largest integer determinant

~~~sh
mkdir -p .runs
python3 -B -O integral/construct.py 3 101 .runs/eight.json --base 4 --prime 7
python3 -B -O integral/audit.py .runs/eight.json --all
python3 -B -O replay.py integral
~~~

For an optional exhaustive check of all 185,250,786 blocks of the rank-six example, use `python3 -B -O integral/scan_six.py`. This requires a C++17 compiler with signed 128-bit integers. The ordinary [modular verifier](integral/) covers every block without that enumeration.

## Check two fixed blocks and two signals

~~~sh
python3 -B -O pairs/certificate.py dispersion/large/mod-24.json pairs/records/mod-24-23-volume.json --volume-below 1/79000
python3 -B -O pairs/certificate.py dispersion/large/mod-24.json pairs/records/mod-24-1-omega.json --omega-below 1/29500
python3 -B -O pairs/signals.py dispersion/large/mod-24.json pairs/witness/mod-24-1-omega.json --check
python3 -B -O figures/two.py --check
python3 -B -O replay.py pairs
~~~

The first two checks cover every positive gain setting and invertible common change of coordinates. The third directly evaluates the two unit-row measurement vectors. The fourth checks the [selection figure](figures/two.svg), including the one differing sensor. The fifth compares all 23 records and witnesses by two methods. The [search guide](pairs/) includes both exact objectives, checkpoint rules and a fresh regeneration at the stored trial weights. NumPy is needed to generate a new trial field.

The [22-bit example](rounding.md) uses a second choice of scales for the two signals. Run `python3 -B -O figures/rounding.py` to check every reading and bit depth on the unit ball. Add `--json` for the signal construction and all 2,820 integer codes.

## Check the short list or compare gains

```sh
python3 -B -O dispersion/verify.py dispersion/large/mod-24.json dispersion/large/list-24.json --require-bits 24
python3 -B -O figures/blocks.py --check
python3 -B -O tilt/performance.py
python3 -B -O replay.py dispersion
python3 -B -O replay.py tilt
python3 -B -O replay.py tilt-noise
```

The first command checks a bound for all positive gain settings without enumerating over 16 trillion blocks. The second verifies the [selection diagram](figures/blocks.svg) against the exact block labels. The third checks the numerical inequalities for the two noise models in the seven-sensor example. The [list guide](dispersion/) shows how to regenerate the large examples, resume between dimensions and check the results independently. The [gain guide](tilt/) explains how to refine a trial and simulate noisy reconstructions. Only the last command above needs numerical packages.

The [seven-gain demonstration](figures/gains.html) opens offline in a browser. To check the JavaScript arithmetic independently, run `python3 -B -O figures/check_gains.py` from a trusted checkout with Node.js 18 or newer on the path. It compares output with a signed permutation expansion and integer square roots at 2,230 settings. The continuous guarantee comes from the proof and the exact list certificate.

## Find a weak block or protect a list

```sh
python3 -B -O spread/core.py orbits/unit/free-4.json .runs/fixed --core 0 1
python3 -B -O spread/proof.py orbits/unit/free-4.json .runs/fixed/trial-000000.json --signals
python3 -B -O spread/proof.py spread/stress/power-64.json spread/stress/power-64-92511-0.json --digits 14
python3 -B -O spread/lists.py spread/examples/cycle-5.json .runs/design.json --resolution 4
python3 -B -O spread/check_list.py spread/examples/cycle-5.json .runs/design.json --resolution 4
python3 -B -O replay.py spread
```

The first pair searches the [seven-sensor example](spread/) and checks a pair of signals using exact arithmetic. The third command verifies one block among more than $10^{37}$ in a design with 127 rows. The next two construct and verify a design for prescribed blocks using a common cap on the row lengths. Use fresh output paths for new designs. The [search guide](spread/) explains continuation, the two scaling conventions and the separate determinant algorithm. All six commands use the Python standard library.

## Choose or check one replacement

```sh
python3 -B -O completion/verify.py completion/certificates/random4.json.gz
python3 -B -O completion/audit.py completion/certificates/random4.json.gz
python3 -B -O completion/finite.py
python3 -B -O completion/check_aim.py completion/aimed.json
python3 -B -O replay.py completion
python3 -B -O replay.py completion-large
```

Only the last two commands here need NumPy and SciPy. The first four test the proof readers, a bound on mean error and a pointing tolerance. The standard suite regenerates the eleven smaller inputs, checks the optima and the interval arguments, compares the tables with LaTeX and independently repeats the 40 simulation comparisons. The larger suite regenerates the four inputs in dimension six and reads all 57,183 terminal cases in two ways. See the [sensor guide](completion/) to optimize new rows, resume a search or change the pointing requirements.

## Recover a measurement space and check its score

```sh
python3 -B -O unsigned/blocks.py unsigned/lifts/block4.json
python3 -B -O unsigned/audit.py unsigned/lifts/block4.json --table unsigned/tables/block4.json
python3 -B -O replay.py unsigned
```

The first two commands verify the same 35 blocks in different coordinates. The second also checks the original rounded volume table. The last replays the seven-row optima, noise inequalities and finite examples. See the [worked example and search instructions](unsigned/) to generate your own measurements, resume an optimization or repeat the paired experiment.

## Check a symmetry limit or use a sensor array

[Seven ready-to-use arrays](symmetry/) include a NumPy loading example, integer certificates and two optional resumable search methods. The first two commands below check one comparison. The last checks all orders, the seven lower bounds and the four small-noise coefficient comparisons.

```sh
python3 -B -O symmetry/proof.py symmetry/orders/order-21.json
python3 -B -O symmetry/arrays.py --dimensions 11
python3 -B replay.py symmetry
```

The reference values for the order-15 winner and prime Paley examples are prior results. The [symmetry guide](symmetry/) distinguishes their verification from the new upper certificates. The Lean replay also checks four theorems in [HarmonicCertificates.lean](symmetry/HarmonicCertificates.lean) after the ordinary library build.

## Reproduce the power calculation, figures and outlier tests

These commands use the Python standard library. [The guide](gain/) explains the two choices of mean, the exact tests and which estimates are proved analytically.

```sh
python3 -B -O gain/check_powers.py
python3 -B -O gain/check_tables.py
python3 -B -O gain/check_moments.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O gain/blocks.py certificates/frames/m4.json --check-plot gain.tex
```

The first command checks the scale inequalities and all seven intervals covering the error norms. The second compares the margins, Figures 4 and 6 and Table 4 with the LaTeX. The third checks angular sums and row ratios for three integer arrays and complementary minors. The last compares the 35 markers in Figure 5 with a direct spectral calculation. Inside an extracted archive run in `anc/` and use `../gain.tex` as the final argument.

```sh
python3 -B -O gain/equalize.py orbits/unit/free-4.json weights-4.json
python3 -B -O gain/check_equalize.py --digits 12 weights-4.json
python3 -B -O gain/sum_decode.py weights-4.json --integer-design
python3 -B -O gain/audit_scores.py
python3 -B -O gain/audit_noise.py
```

Only the last command in this group needs NumPy. The [guide](gain/) describes the observation format, the two normalizations, the resume option and the error certificate. The simulation uses synthetic signals.

The Lean replay checks eight statements each in [Angular.lean](gain/Angular.lean) and [MixedWidths.lean](gain/MixedWidths.lean), plus ten in [Weights.lean](gain/Weights.lean). These cover selected scalar estimates and finite inequalities, including the upper bound from a witness at each sensor. The full analytic argument is in the paper.

## Design and rank checks

The [optimizer guide](orbits/) gives commands for new directions, all three normalizations, independent verification and matched noise simulations. The [rank examples](lines/) can be regenerated and checked without numerical dependencies. To repeat both papers' larger finite checks use

```sh
python3 -B -O lines/verify_defects.py --table --matrix-through 729 lines/examples/*.json
python3 -B -O orbits/paley_opt.py 29 37 --dir .runs/paley-opt
```

The second command rechecks every stored orbit mask and rebuilds the integer screening programs. It requires a C++17 compiler with signed 128-bit integers. Both commands can take considerably longer than the small replay.

## Certificate suites

| Command after `python3 -B -O` | What is recomputed |
| --- | --- |
| `replay.py unsigned` | Verify the exact determinant minimum, matrix, score, slope and error bounds. Regenerate the rounded examples and flag benchmark. Check all 14 score files by two methods. |
| `replay.py symmetry` | Check all 18 orders by two different methods, verify seven sensing arrays, and compare four limits for the expected squared error. |
| `replay.py lines` | Reconstruct all eight fields and the reported half sets, check both loss bounds and verify the example ranks directly through field order 125. |
| `replay.py orbits` | Verify all 35 certificates, repeat the proofs on the other Gram matrix, check the metric error bounds and test the Paley class arguments through 17. |
| `replay.py restrictions` | Regenerate the three lists of ordered restrictions, check the scores in each reduced dimension, and verify both volume ratios for every pair. |
| `replay.py gain` | Compare extrapolation calculations and complementary minors, verify exponent margins, regenerate spectral sums and prove the three maximizers unique by isolating all roots. |
| `replay.py weights` | Verify 14 sum-score certificates against their inputs, audit all 39 normalized comparisons using exchanges and test three exact reconstructions. |
| `replay.py weight-comparisons` | Regenerate the 39 score records using Gram matrices and check the numerical noise table independently. Requires NumPy. |
| `replay.py projections` | Regenerate the Parseval profiles from three integer direction files and check the score, projected angles, row deletions and volume ratios with separate implementations. |
| `replay.py channel` | Optimal harmonic weights at 19 rows, all eleven seven-row maximum norm certificates and both design comparisons, the dimension-five obstruction, an exact ambiguity and both criteria for each of six refined arrays. The Euclidean lower checks in high dimensions take longest. |
| `replay.py criteria` | All 23 certificates for seven-row distortion, total energy and least squares. Rechecks both bounds on the rounded row-constrained least-squares example. |
| `replay.py full` | All 11 sign classes, the criteria suite, both asymptotic certificates, analytic examples, all direction and balanced examples, all cyclic brackets, comparisons, the small Paley records through 29 and all five decoder pairs. |
| `replay.py full --fast` | Same claims, with one-sided integer Schur elimination and rational retries in place of the fraction-free recursion for the direction and balanced examples. |
| `replay.py independent` | All direction records, including those underlying the equal elliptic grids, using a separate column-side integer calculation. This can take hours. |
| `replay.py amplification` | Checks all seven worst-case least-squares intervals and their input directions with C++17 acceleration. The single-record `--direct` alternative in [the decoder guide](decoder/) needs only the standard library. |
| `replay.py paley` | Compiles the two integer checkers, verifies the orbit data and replays the screen and final characteristic polynomial tests at 29 and 37 with 128 candidates for refinement. |
| `replay.py opposite` | Check covering ratios, optimal gains, the separation and the article tables. |
| `replay.py quantized` | Verify grid and sign bounds, finite examples and the design comparisons. |
| `replay.py quantized-noise` | Cross-check simulated reconstruction statistics with a second solver. |
| `replay.py integral` | Check integer examples, height bounds and the finite estimate for primitive directions. |
| `replay.py pairs` | Recompute the two-block bounds, exchanges, signal pairs, seven table rows and slot example. |
| `replay.py dispersion` | Recheck the 26 short lists, independent exterior sums, three large examples and figure values. |
| `replay.py tilt` | Reproduce the gain intervals, independent audit, exact noise comparison, a sharp family and the displayed numbers. |
| `replay.py tilt-noise` | Independently replay the 20 simulation summaries with NumPy and SciPy. |
| `replay.py spread` | Recompute the 16 witness comparisons and 13 exhaustive populations, audit the counts, check the printed values and verify the three list examples. |
| `replay.py completion` | Eleven designs, the seven-sensor example, robustness and the simulation tables. |
| `replay.py completion-large` | The four six-dimensional designs and their compressed proofs. |
| `replay.py tests` | Regression suites for designs, decoders, weights, projections, symmetry, rounded inputs, exact bounds and resumable searches. Numerical and compiler tests are skipped if the corresponding dependencies are absent. |
| `replay.py lean` | Checks the [Lean input hashes](lean/replay.json), builds the pinned package and compares the printed axiom lists with the record. See [Lean instructions](lean/) for initial cache setup. |

Separate invocations permit targeted checks. For example, the largest analytic tight record has 352,716 square blocks. The independent decoder check in dimension ten visits 262,144 sign classes after testing 92,378 square blocks.

```sh
python3 -B -O elliptic/check_tight.py certificates/elliptic/tight-11.json
python3 -B -O design/accelerate.py --sanitize certificates/frames/m10.json certificates/tight/m10.json
python3 -B -O design/check_cyclic.py certificates/cyclic/cyclic-10.json
python3 -B -O decoder/compare.py certificates/recovery/pair-10.json
```

The C++ programs use signed 128-bit integers. The sanitizer flag requires a supporting compiler. Use a fresh working directory for initial scans. Treat saved state as private local working data. An independent validation starts from the supplied certificates and checkers, without trusting a cache from a search.

## Check the new results in use in Lean

After `python3 -B -O replay.py lean`, run the following in the same checkout.

~~~sh
cd lean
lake env python3 -B ../applications/check.py
~~~

[The six examples](applications/Checks.lean) import all six companion modules. The [driver](applications/check.py) builds them into a temporary directory and checks each example's list of axioms. These examples are additional to the 217 named statements in the main replay.

## Geometry after projecting off rows

Use [the geometric profiler](crowding/) to work with the Parseval normalization in the crowding theorem. The score is for the array after whitening. Each sample uses every deletion of $m-3$ rows and the reciprocal volume of those rows as the sampling weight. The helper checks the three-dimensional separation threshold using integer comparisons.

```sh
python3 -B -O crowding/profile_frames.py certificates/frames/m4.json
python3 -B -O crowding/verify_profile.py crowding/examples/m4.json
python3 -B -O crowding/distances.py certificates/frames/m4.json --threshold 3/4
python3 -B -O crowding/verify_distances.py crowding/deletions/m4.json
```

For a search over reduced designs, [choose one row to project off and one to remove](volumes/). The saved score refers to the whitened columns after the two operations. The default initially normalizes each input row. Pass `--raw` to whiten the raw integer array instead. Run the independent verifier after any resumed search.

```sh
python3 -B -O volumes/restrict.py certificates/frames/m5-refined.json --checkpoint .runs/pairs --save pair-result.json
python3 -B -O volumes/verify.py pair-result.json
```

## Individual measurement errors

The [harmonic weight programs](exchange/) require no numerical dependencies. For [per-channel design and decoding](radius/) use the commands below to check the reduced and complete lists of 7-row candidates, the dimension-five family, and the dimension-five and six refinements. The separate checker uses weakened and strengthened rational arrays and makes no assumption about the sign restriction.

```sh
python3 -B -O radius/compare.py
python3 -B -O radius/five.py
python3 -B -O radius/verify_refined.py 5 6
python3 -B -O radius/midpoint.py
```

## Search and numerical experiments

The reference numerical environment was Python 3.12.16 with [pinned packages](requirements.txt). In a shell supporting POSIX environment variables one can use

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B -O replay.py tests
python3 -B design/search.py 4 --kind tight --dir .runs/start
python3 -B design/export.py .runs/start/m4-tight-0.json .runs/candidate.json
python3 -B -O design/independent.py .runs/candidate.json
```

Continue with the detailed guides.

* [Design](design/) covers the changing active set, optimization after contracting a row, exact tightening, support and weight optimization, Paley orbits, reference baselines and synthetic amplitude experiments. The defaults in `bench.py`, `multistart.py`, `experiment.py`, `ensemble.py`, `summary.py` and `paired.py` specify the CSV protocols. Results and seeds are stored separately from proofs. Numerical trajectories can vary between platforms.
* [Seven measurements](four/) separates numerical discovery from the proof of global optimality. The displayed approximate rows alone do not identify the optimizer.
* [Other design objectives](criteria/) explains how to realize the column-isometric, trace-constrained and least-squares optimizers and regenerate their certificates.
* [Elliptic grids](elliptic/) documents generation, equal and unequal counts, rigorous tails, exact balancing and analytic versus rounded frames. Exponentially ill-conditioned numerical outputs can lose rank at finite precision.
* [Sensing errors](calibration/) gives the exact per-array verification and the paired simulations with known and nominal rows. Run `python3 -B -O calibration/verify.py --sanitize` for the 486 direction records. These use their own replay, separate from `replay.py full`.
* [Recovery](decoder/) gives the rational observation format, a worked example, the center and least-squares solvers, and the independent verifier for their outputs.

For the fixed-surplus construction, the strip-width check uses integer coordinates. The orthogonal complement and the Fourier generators print approximate matrices as CSV.

```sh
python3 -B design/strip.py 5 --check
python3 -B design/strip.py 4 --complement
python3 -B design/spectral.py 13 7 gaussian
python3 -B design/spectral.py 5 3 two
python3 -B -O design/two_extra.py 5 --digits 17
```

## Manuscripts

Each article has a standalone LaTeX file with an inline bibliography, PDF and source archive. The archive has one top-level TeX file. Run article-specific computational commands from `anc/` when that directory is present. The aggregate suites above run from the repository folder.

```sh
python3 -B build.py
python3 -B build.py --keep .runs/rebuilt paper seven recovery
```

The first command compares all archive members against the checked-out sources, then compiles the extracted versions three times in temporary folders with shell escape disabled. It rejects missing or extra members, TeX errors, warnings and box defects. Use a fresh directory with `--keep` to inspect the output of any selection. The builder uses pdfLaTeX and the packages listed at the top of [build.py](build.py). For a byte comparison in the same TeX environment use `--match`. Different font and TeX versions can change the bytes. The explicit `--write` option replaces the named PDFs and source archives. The usual check leaves the tracked files unchanged.
