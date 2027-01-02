# Reproduction guide

Use a fresh extraction when rerunning every benchmark. Benchmark modules rewrite their named generated files. The published plan and its comparison should be kept together. Run commands at the project root. No global installation is required.

## Levels of evidence

| Check | What it establishes | What it cannot establish |
|---|---|---|
| Archive manifest | Every listed byte matches the packaged copy. | Mathematical truth or provenance outside the bundle. |
| Rational checks | Finite minimax answers and named interval inequalities under their assumptions. | Correctness of an unverified physical forward model. |
| PDE arguments | A mathematical implication subject to the stated hypotheses and independent proof review. | Priority, peer review or formal machine verification. |
| Independent solvers | Error and sensitivity of the tested cases, including model mismatch. | A continuum error bound for an arbitrary mesh. |
| Real water tank | Prediction on unused physical voltage measurements. | Live sensing, universal image accuracy or a superiority claim over all other designs. |

The development run used CPython 3.12.16, NumPy 2.5.5, SciPy 1.18.1 and Node 24.14.0 on a Mac. A separate system Python was used for the dependency-free verifier. Use equivalent compatible versions if the exact environment is unavailable. Last digits of floating-point results can vary. The high harmonic orders and nearly cancelled responses are particularly sensitive.

## First check

~~~sh
python3 -B tools/verify.py
python3 -B proofs/ball.py
python3 -B proofs/order.py
python3 -B proofs/shift.py
python3 -B proofs/noisy_wave.py
python3 -B proofs/mask.py
python3 -B proofs/separation.py
python3 -B -m inverse_physics examples/thermal.json --pair star triangle --fixed
python3 -B -m inverse_physics examples/bridge.json --observe tap4 1/4 --fixed
python3 -B -m inverse_physics examples/rod.json --fixed
node tests/ui.test.cjs
~~~

The first command checks the supplied records and runs the core examples, plus archive hashes when a manifest is present. The following checks rerun integer and rational margins and the polynomial identities of the scattering proof. The JavaScript harness executes the scripts embedded in the actual single-file app against a minimal document fixture. It compares exact policy paths, greedy paths and all fourteen views, including 18 independent comparisons of JavaScript and Python area estimates. Optional native canvas rendering uses the RENDER_CHARTS environment flag and a separately installed @napi-rs/canvas. These tests do not run a browser layout engine.

## Six readings and the local resolution limit

From the project root the following commands use only the Python standard library. The first two use large integers and may take several minutes.

```sh
python3 -B proofs/receivers.py
python3 -B proofs/relative.py
python3 -B -m benchmarks.receiver_replay
python3 -B -m unittest discover -s tests -p test_receivers.py
```

The [64-wall proof](../proofs/receivers.py) checks the archived [integer inputs](../proofs/receivers-input.json), the entire circle using 8,192 cells, and the [control plan](../proofs/receiver-plan.json). Compare its output with [receivers.json](../proofs/receivers.json). The [six-pair proof](../proofs/relative.py) computes its own outgoing trials, checks their residuals and then encloses both a near-optimal gap and the largest possible gap over the full circle. Its [output](../proofs/relative.json) uses integer multiples of 10⁻⁶⁹ for the gap and error fields. Keep assertions enabled. The first two checks are included in the full verifier.

With NumPy and SciPy installed, these commands run the search and two independent propagation checks. Choose new file names for the outputs. A generated candidate must pass its own proof before use. Last digits of the search can vary by linear algebra library.

```sh
python3 -B -m benchmarks.receiver_design candidate.json
python3 -B proofs/receivers.py --plan trial-plan.json --write-plan candidate.json
python3 -B -m benchmarks.receiver_check
python3 -B -m benchmarks.receiver_replay --generate separate.json
```

The [two comparison sweeps](../benchmarks/receiver_check.json) test all walls at 63 separating angles and 113 other angles off the proof grid. The [archived measurements](../benchmarks/receiver_readings.json) come from a shifted 960-node combined-field boundary integral calculation at the 63 settings. The replay challenges the analytic controller with errors at both endpoints of its allowed noise interval and eight successive phase choices. They are simulations. The solver's accuracy at these walls does not justify generalizing its observed error to a new wall.

The [64-wall article archive](../paper/one-wave-menu-source.zip) has the first, third and fourth checks and the scientific scripts. The [resolution article archive](../paper/wall-detail-source.zip) contains the second check. The complete [lab](../demo/index.html) includes a reduced measurement table and display-only samples of the wall relief. The decision logic uses the integer predictions and replies.

## The disk, the fifth receiver and the general wall

~~~sh
python3 -B proofs/maps.py
python3 -B proofs/ends.py
python3 -B proofs/poles.py
python3 -B proofs/jets.py
python3 -B proofs/twins.py
python3 -B proofs/sweep.py
~~~

Run the six scripts from the project root with assertions enabled. The dependency-free verifier reruns them and compares their JSON outputs with the saved [map identities](../proofs/maps.json), [sector calculations](../proofs/ends.json), [pole limits](../proofs/poles.json), [jet identities](../proofs/jets.json), [existence certificate](../proofs/twins.json) and [continuous search](../proofs/sweep.json). The trace enclosures are the expensive part. The continuous search assumes that the two trials have passed the preceding existence check. It rechecks every whole-degree prediction supplied to the lab. The ordinary-differential and complex-analytic arguments remain proofs to read.

For the fifth-receiver source ZIP, run the last three commands after extraction. These include both the 640-site interval trace and the cover of the full angle circle. The exact matching wall is an existence result inside a parameter box. With the scientific environment below, run `python -B -m benchmarks.impostor --refit` to propose a new table under work, then `python3 -B proofs/twins.py work/rebuilt-twins.json` to test it. Linear algebra and last digits vary by platform. The archived inputs remain unchanged. The continuous certificate uses the archived tables.

For the withheld simulations, the layer solver generates shapes with its own FFT boundary representation. The inverse uses interior point sources. Eleven readings reach the initial fit. The design and its forecast are recorded before the next reading is revealed. The first design comparison and the later optimization retry use [separate](../benchmarks/map_protocol.json) [protocols](../benchmarks/restart_protocol.json). The latter names its two development cases and uses a fresh seed for twenty further objects.

## A new control and an independent heat solver

Run `python3 -B -m unittest discover -s tests -p test_width.py` to compare the finite policy thresholds with the literal subset recurrence, check all closed error ties in the examples and test the analytic piecewise-constant transfer. The [integer program](../proofs/shift.py) for the one-sided scattering test uses exact rational intervals. It checks every radius and direction in the two specified inequalities through a finite cover.

With the scientific packages below, run `python -B -m benchmarks.thermal`. Add `--write` to regenerate [thermal.json](../benchmarks/thermal.json) and [rod.json](../examples/rod.json). The shooting integration and a separate finite-element calculation solve the boundary value problem for 30 triangular profiles. Check 870 flux intervals, the comparison across four mesh levels and 120 extreme-error histories. Only the integral bounds guide the policy. Neither solver supplies the prediction library.

## Continuous size proof

Run python3 -B proofs/equator.py for the complete two-dimensional and three-dimensional arithmetic sweep. It is slower than the default check. Its 10,292 planar and 7,578 spatial rectangle tests cover the continuum through kR = 16, including an analytic treatment of the origin and infinity. For a partial run add --from-size 5 --through 6 --dimension 3. The complete output is [equator.json](../proofs/equator.json). The smaller-sphere energy and zero-exclusion calculation in [barrier.py](../proofs/barrier.py) is independent of the rectangle traversal. It uses the same elementary Bessel enclosures. The standard-library verifiers reject optimized mode.

[noisy_wave.py](../proofs/noisy_wave.py) reads [32 recorded samples](../benchmarks/noisy_wave.json) by default. Try --target 1/1000 for an inconclusive result. To audit a subset, supply --input with the same JSON schema and only every fourth or every second sample, starting at index zero, and change receivers to 8 or 16. The center proposal is fixed from the initial eight readings. Sample components are integers in the declared units, and the error is an absolute complex radius. The code presupposes k = 1, incidence along the positive first axis, the prescribed near-unit radial band and continuation prior. A witness failure means this verifier cannot justify a stop. It does not reject all models.

## Solver checks

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e '.[solvers]'
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python -B -m unittest discover -s tests -v
~~~

The numerics depend only on NumPy and SciPy. If those already exist, run the commands with that interpreter. The package can also be imported directly from this directory. Keep assertions enabled in tests and benchmark scripts.

## Twin conductors

~~~sh
python3 -B proofs/power.py
python3 -B -m benchmarks.bands
python3 -B -m unittest discover -s tests -p test_bands.py
python -B -m benchmarks.bands_weak
~~~

Use the project root or a fresh extraction of the [standalone paper](../paper/power-of-feedback-source.zip). The first three checks require only the standard library. The last uses NumPy and SciPy. Append `--write` to a benchmark in a working copy to regenerate its JSON. The [arithmetic check](../proofs/power.json) bounds the thresholds reported in the paper. The [two histories](../benchmarks/bands.json) contain integer power changes, one common prefix per strategy and two different endings. Pass the raw power loss to the policy. The code applies the scale and offset internally.

## Scalar power and feedback

~~~sh
python3 -B proofs/feedback.py
python3 -B -m benchmarks.feedback
python3 -B -m unittest discover -s tests -p test_feedback.py
python -B -m benchmarks.feedback_modes
~~~

The first command is the rational proof check and also works in the extracted one-or-two TeX archive. The next two use the full project and the standard library. The last requires NumPy and SciPy. Compare the [integer bounds](../proofs/feedback.json), [nonlinear runs](../benchmarks/feedback.json) and [modal comparison](../benchmarks/feedback_modes.json). Add `--write` to either benchmark command in a working copy to regenerate the record. The numbers of *required* measurements are proved for the entire object classes. The maximum observed in the replays is a separate statistic.

## Benchmark map

Run a row with python -B -m benchmarks.NAME using the first column. The order below respects the generated dependencies. For records with no module of the same stem the destination is named explicitly.

| Module | What to inspect |
|---|---|
| bands | Enclose every nonlinear response of both witnesses on two complete protocols. Add `--write` to save. |
| bands_weak | Compare two Jacobi basis resolutions with the transmission calculation. Add `--write` to save. |
| feedback | Recompute the controller decisions for all 1,152 episodes and four complete traces. Use `--write` to save. |
| feedback_modes | Compare all 144 six-mode power matrices with a separate implementation. Use `--write` to save. |
| poles | Compare graded and uniform quadratures with a disk derivative for 14 nearly cancelling wall pairs. Use `--write` to save. |
| twins | Compare the archived trial fields to a disk series and two independent layer-potential resolutions. Rebuild the full lab angle table. |
| maps | Compare 11 or 12 complex receivers on 16 unknown outlines and four higher-degree controls using a fixed protocol. |
| restart | Retry high measured residuals on two development cases and twenty new simulations. Uses the original maps record to check the development inputs. |
| thermal | Compares two solvers on a heated rod and tests a flux policy at two noise levels. Also writes examples/rod.json. |
| finite | 200 independently enumerated tiny decision problems, all chain cases through length ten, the thermal pair and rational disk comparison. Rewrites examples/disks.json. |
| enclosure | Continuous collinear parameter boxes, outer hulls and retention of a jointly feasible example. This uses both earlier readings after each subdivision. |
| spread | Six rounded power readings. The higher-order pair intervals and rational variance inequalities certify the displayed enclosure. |
| ellipses | Compare the Mathieu forward solver to independent point sources, with three rotated ellipses and a 12 versus 180 split. Complex angular growth under known parameters is a separate numerical control. |
| paths | Replays the initial pressure-path rule, with point sources, twelve development shapes and pilot failures. |
| buffered | Changes forward solver, uses 24 new shapes plus a negative control, and saves the lab replay under work/buffered-views.json. |
| crossed | Evaluates two switched pairs, the analytic angular modes, contact drift and a directional null example. |
| preview | Generate the exterior pressure display and verify the spectrum against the archived point-source data. Creates work/preview.json. |
| wave_validation | Writes waves.json. Analytic partial waves, source collocation on separate boundary grids, a phase alias and a radial counterexample that is not plane-wave incidence. |
| flow | Reads wave_protocol.json. Generates data with point sources, reconstructs with another basis and preserves the instability at excessive cutoff. Includes fixed-amplitude-error phase draws, backward paths and corrugated pairs. |
| noisy_wave | Fit the initial proposal using eight angles from a 32-receiver generator. This rewrites the synthetic measurement file. Recheck with proofs/noisy_wave.py. |
| probe | Coupled cylindrical waves for a hidden Dirichlet disk and a known penetrable probe. Includes radial illumination controls. |
| probe_independent | Reads probe.json, independently solves with point sources, and checks the predicted best position and boundary residuals. |
| annulus_search, homotopy, resonance | Failed continuations. Check the omitted equation, the unsampled wall and whether the actual plane endpoint was reached. Runtime depends on the numerical library. |
| rates | Electrical multipole stress tests and the crossover sweep. The simulated finite mode norm is not an interval bound. |
| fourier | Test for negative angular modes, and a deliberately misspecified single-disk fit. |
| topology | Finite-element conductivity adjustment after a thin bridge. Constant geometry mesh, spatially varying conductivity. |
| cut | Moving, interface-fitted mesh with known constant conductivity. Three separate fits, then three higher resolutions with the last shape and eight-contact test fixed. |
| strip | Full internal graphs, dimension-optimal scans of a boundary response and a noise sensitivity experiment. |
| contact_scan | Two contact arcs with unknown baseline, multiple current panels per switched site and a coarser inverse. |
| masks | Rapidly varying metric and impedance, spectral Robin predictions and a separate physical triangular mesh check. Run proofs/mask.py for the all-mask bound. |
| shape | Single sine current, source collocation and independent triangular data. Invert the arclength-labelled voltage traces and compare areas. |
| cross_solver | Fourier and electrode-panel predictions versus independent triangle measurements. Creates work/tank_demo.json. |
| plans | Requires the preceding file. Writes the exact count policies and examples/tank.json. |
| real_tank | See below. Requires pinned water-tank files. |
| real_comparison | Reads the frozen plan. Writes tank_comparison.json for 128 random equal-budget designs. |
| build_demo | Combines computed files, the working data tables and the demo sources into demo/index.html. |
| maxwell | Optional independent LIGHTCONE test below. |

## Pinned real data

[Data origins and notices](../THIRD_PARTY.md) apply. Files come from a public GitHub mirror at a pinned commit. The fetch flag saves each file only if its SHA-256 agrees. Existing mismatched files are rejected. To run offline, supply the same nine verified files under work/ktc/ using their original names. All subsequent reads check their digests.

~~~sh
python -B -m benchmarks.real_tank --fetch --plan
python -B -m benchmarks.real_tank
python -B -m benchmarks.real_comparison
~~~

The first step fits water and chooses the drive set using a seeded group split. It writes tank_plan.json before evaluating target data. The evaluation uses 16 held-out injection columns per phantom. Reversals and repetitions stay together. Water-baseline subtraction uses the known reference across all channels. The masks are used after fitting. The activity is retrospective. The selection of the twelve injections does not depend on the target responses. The 128 equal-budget comparison is recorded in [tank_comparison.json](../benchmarks/tank_comparison.json).

## Offline demo and paper

~~~sh
python -B -m benchmarks.cross_solver
python -B -m benchmarks.plans
python -B -m benchmarks.preview
python -B -m benchmarks.paths
python -B -m benchmarks.buffered
python -B -m benchmarks.crossed
python -B -m benchmarks.build_demo
node tests/ui.test.cjs
sh paper/build.sh
~~~

Fifth receiver uses benchmarks/twins.json. Twin conductors uses benchmarks/bands.json, with currents and powers checked against the exact replay. One disk or two uses only the drive specifications and raw replies from benchmarks/feedback.json. The browser recomputes the next choice. Heat flow uses benchmarks/thermal.json. The wave path comparison uses work/buffered-views.json from benchmarks.buffered and the records in benchmarks/crossed.json. Building the demo also needs work/tank_visual.json produced by the real-data step, as well as work/tank_demo.json and work/preview.json. The shipped HTML works without those tables. Open it as a local file in a browser. The optional rebuild of paper illustrations additionally needs Pillow and ReportLab, the preview table, the new wave comparison, the real-data visual table, NumPy and the benchmark records. Run python -B paper/figures.py before sh paper/build.sh. The supplied vector illustrations are already typeset. The default build typesets the book and all nine stand-alone papers. To build a subset, append one or more names to the shell command. Valid choices are main, schiffer, exterior-maps, four-receivers, one-sided, one-tone, second-look, two-drives, one-current and contact-scan. The build uses pdfLaTeX with standard packages including Latin Modern, microtype, geometry, booktabs and hyperref. Shell escape is off. To redraw the repository animation after the preview calculation, run python -B tools/cover.py with Pillow and NumPy. It takes the chart from the archived complex amplitudes, labels and pressure field. To redraw the receiver illustration from its archived readings and continuous certificate, run python -B tools/receiver.py with the same dependencies. Fonts depend on the host.

## Electromagnetic integration

The three module hashes in [the recorded run](../benchmarks/maxwell.json) match LIGHTCONE revision 8ee7d2f3e1ea45936f35a1b14a72689294b9060d. An independent extraction also passed with a modified check_maxwell.py (SHA-256 50d5ea7b3c8e5bdcc904c335cdad838fdd90c7c948fbede6a33a9fa43bbd742b). The source hash was the only difference in the two result files. The nine numerical comparisons, selected experiment and surviving material model were identical. This check covers only the recorded small discrete cases.

Place an authorized LIGHTCONE checkout on the import path. For example, with LIGHTCONE_ROOT set to its root, run the following from the project root.

~~~sh
PYTHONPATH="$LIGHTCONE_ROOT" python -B -m benchmarks.maxwell
~~~

Compare source_sha256, reciprocity, the independent sparse residual and the measured relative errors in [maxwell.json](../benchmarks/maxwell.json). The adapter and engine import without a checkout when this optional experiment is omitted. A changed upstream solver deserves an explicit recheck even if its interface still imports.

## Packaging

Each stand-alone paper has a separate source ZIP. Extract it to an empty directory and run `pdflatex -no-shell-escape -halt-on-error schiffer.tex` there three times, replacing the filename with the relevant root filename for the other papers. Use a current TeX distribution with the AMS classes and the packages listed above. The figures are included. Run `python3 -B tools/articles.py` from the project root to regenerate all eleven archives.

Run python3 -B tools/package.py to create a local, deterministic source ZIP under release/. It includes the paper, standalone demo, reviewed sources, benchmarks, examples, tests and a SHA-256 file manifest. It excludes environments, working data, raw measurements, review packet snapshots and other private working state. Extract the archive into a clean directory and run tools/verify.py from its project root before regenerating any files. Generated output changes will intentionally change their hashes.
