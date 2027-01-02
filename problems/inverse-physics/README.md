# Inverse Physics

**Can one sound wave reveal the shape of a hidden object?**

A disk and a different smooth, strictly convex object give **exactly the same four complex readings**. One encloses over 7.448% more area. Place a fifth receiver at 338° and a noisy reply can still fit both. Move it a fraction of a degree and one reading settles the choice.

[![A disk and its rival under one plane wave. Four identical readings. With absolute error 0.026945, moving the fifth receiver from 338 to 337.78125 degrees separates the two.](docs/fifth-receiver.png)](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/inverse-physics/demo/index.html)

[**Download the interactive lab**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/inverse-physics/demo/index.html) · [**Read the proof**](paper/four-receivers.pdf) · [**Get all code and papers**](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/inverse-physics/inverse-physics.zip) · [Reproduce the results](docs/reproduce.md)

Save the HTML file and open it offline. Choose **Fifth receiver** and set the error to **±0.026945**. Select **Best whole degree** and take a reading. Then choose **Fine placement** and read again. The graph uses the computed complex signals. The [integer checks](proofs/twins.py) and [continuous bound](proofs/sweep.py) enclose the underlying continuum example.

## Can six readings do the work of 63?

[![A single incoming plane wave and 64 obstacles. Six successive receiver choices identify wall 47.](docs/wave-menu.png)](paper/one-wave-menu.pdf)

**Exactly six with feedback. Exactly 63 with fixed angles.** All 64 walls are smooth, strictly convex and enclose the same area. Each reading is one complex number from the same incident wave. The [proof](paper/one-wave-menu.pdf) covers every possible angle, including those between all 8,192 grid points. It assumes a known library and an absolute error radius between 1/2,400,000 and 1/1,500,000.

Open **Six readings** in the [offline lab](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/inverse-physics/demo/index.html). Preview the 64 complex predictions before the first reading. Each shared reply keeps an entire group possible. Try **Worst fixed case**, finish the run and undo the last reading. Now change the strategy to **Halve the field**. The hidden wall stays the same.

The [construction](paper/menu-realize.tex) goes further. At any prescribed frequency, one plane wave can reproduce the decision costs of any finite collection of binary tests. That includes q adaptive readings versus 2ᵠ − 1 fixed readings. The obstacles can be arbitrarily close to a ball and agree on any prescribed finite number of polynomial moments. The noise level can be extremely small.

## How much detail survives the trip?

[![Six checked pairs. As ripple order rises from 20 to 60, the largest far-field difference falls from about 5.75 times ten to the minus 13 to about 1.56 times ten to the minus 57.](docs/wall-detail.png)](paper/wall-detail.pdf)

Two different walls have a radial gap of **1/10,800,000** of the reference radius. The largest signal difference at any angle is below **1.566 × 10⁻⁵⁷**. An [integer calculation](proofs/relative.py) also gives a positive lower bound. The walls differ even after the best rigid alignment.

The [resolution paper](paper/wall-detail.pdf) gives matching local bounds in two and three dimensions. For walls with bounded derivatives through order s, m angular samples per coordinate suffice for wall error of order m⁻ˢ when noise is small enough. At noise ε, useful m is of order log(1/ε) divided by log log(1/ε). Any fixed fraction of arbitrary bad readings below one half changes only the constants. The theorem requires a known neighborhood, an injective class, or a separate step to resolve distant alternatives. **Unrestricted single-wave uniqueness for smooth connected obstacles remains open here.**

## A finite list and a complete pattern

**No finite list certifies roundness.** For any disk or ball at any positive frequency, a different nonround, strictly convex analytic wall can match every chosen complex sample of the same plane wave. A deterministic experimenter can choose the next direction after each reply. A rival exists for each finite transcript, even with angular derivatives. The fifth reading resolves the two pictured candidates. A new rival can match all five.

**Changing the kind of observation matters.** Give the experimenter exact mass, center of mass, any finite number of harmonic moments and fixed exterior potential readings as well. The ambiguity persists. One more scalar, the second moment of mass about the known center, certifies the ball. The [joint result](paper/map-inertia.tex) gives the sharp leading error for this comparison when that last measurement is noisy.

**With all angles**, the [scattering paper](paper/schiffer.pdf) gives a proof for every ellipse in the plane and every ellipsoid in space. The rival may be any bounded C² sound-soft obstacle with connected exterior. The [exterior map paper](paper/exterior-maps.pdf) also proves uniqueness when both planar walls have regular rational exterior maps, with no bound on the degrees or positions of the interior poles. A [separate argument](paper/period.tex) compares a finite Laurent map with any algebraic wall. Both results use one fixed frequency, direction and phase reference. **Arbitrary connected C² obstacles remain an open case here.**

## Can feedback beat every fixed experiment?

[![Two conductors with the same interface and radial mean. The minimum feedback budget lies between 25 and 45 scalar powers. Every fixed plan needs at least 1,830.](docs/power-bands.png)](paper/power-of-feedback.pdf)

**45 readings suffice. Every fixed list needs at least 1,830.** The task is to decide which band of variation is present in a conducting disk. Every permitted current can test two possible patterns against each other. A fixed grid has to cover all pairs. A feedback experiment can rule out an entire group on one side with each comparison. The gap between the required budgets grows without bound in a family of weak perturbations near the noise limit.

In **Twin conductors**, take the common reading. Select **Next current**, measure again and switch endings. The two pictured conductors can share 44 feedback readings and 1,971 readings of the displayed fixed grid. If those were the only two candidates, one current could settle it. The general bounds cover two continuous families, one scalar per unit current, complete boundary access and extreme precision. [Proof and protocols](paper/power-of-feedback.pdf) · [Check both endings](benchmarks/bands.py) · [Exact power intervals](inverse_physics/band_solver.py)


**One disk or two.** In a conducting tank, a single disk can change its size, position and conductivity to imitate a pair. You choose a pattern of current and get one number back. In a [proved example](paper/one-or-two.pdf), **28 adaptive readings suffice and every fixed list needs at least 48**.

Open **One disk or two** in the [lab](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/inverse-physics/demo/index.html). Jump to shot 24 on sample A and take two readings. Watch the current reverse its phase. Choose **Compare** to test the same sample against a fixed grid. The lab recomputes the next current from the measured powers at each step.

The theorem assumes full boundary access, a centered equal pair of known radius and conductivity, and fresh bounded errors. In the example the radius is one ten-millionth of the tank radius and the absolute precision is extreme. The [simulation](benchmarks/feedback.json) uses nonlinear transmission solutions. The [proof](paper/feedback-cost.tex) lets an adversary choose any permitted reading. As the noise approaches the resolution limit in the stated scaling, the optimal fixed budget divided by the adaptive one tends to **3√2**.

## See a reconstruction

[![One-wave simulation. A hidden ellipse is estimated using 12 complex receiver samples. The model predicts 180 held-out directions.](docs/one-wave.gif)](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/inverse-physics/demo/index.html)

In **One wave**, fit twelve complex readings and check the predicted pattern at 180 unseen directions. The rotating signal is a computed field from the [acoustic simulation](benchmarks/ellipses.json). The finite fit assumes an ellipse. The proof uses the complete pattern and permits arbitrary smooth rivals.

**Try to break the reconstruction.** In **Pressure paths**, reveal shape 02. The search slips through a gap and reaches 57% of the solid by mistake. Widen the guard band with the same measurements. Overlap rises from 32.4% to 97.0%. Now try the two disks. The revised algorithm still joins them. [See every trial](benchmarks/buffered.json) · [Read the finite-data proof](paper/one-tone.pdf)

**Switch experiments.** In **Two drives**, select **Hidden from A**. A conductivity change has been arranged across a region where drive A cannot see it. Switch to B. The second reading separates the two states, even with imperfect contacts. The [electrical paper](paper/two-drives.pdf) shows why two fixed drives suffice for comparison of ordered conductors and what a single drive can miss.

**Find a hidden store of heat.** In **Heat flow**, fifteen locations look identical at equilibrium. Raise the heating rate, predict the flux and measure. With a known median, adaptive sensing needs at most three readings at the lower noise level. Any fixed plan needs seven, even with sensors anywhere on the rod. Set the error to half the heating rate and every location can give the same answer. [Read the theorem](paper/second-look.pdf) · [Check the simulated measurements](benchmarks/thermal.json)

## Where the proof ends

**Unrestricted Schiffer uniqueness remains open here.** The argument does not cover every pair of connected smooth obstacles at a prescribed frequency. [Wu and Yang, §7](https://arxiv.org/pdf/2612.38266v2#page=54) state the conjecture. The [literature audit](docs/literature.md) explains why counterexamples with a separate reflector, reentrant corners or a different boundary condition leave it unsettled.

[One-sided tests](paper/one-sided.pdf) cover some other shapes without placing any size bound on the rival. One test requires the wavenumber times an enclosing radius to be at most 9/8 in two dimensions or 15/8 in three. A separate test covers some arbitrarily long connected objects in three dimensions.

The scattering paper also gives **one reconstruction rule for every fixed object**. Continue the measured field from infinity along paths where it stays nonzero. Report the interior of everything those paths cannot reach. For each fixed object and direction this returns the true object except at finitely many frequencies per compact positive band. A smaller rival can still fit that same measurement. This difference between a successful rule and a proof of uniqueness is central to the project.

These are research manuscripts with reproducible computations and bounded independent AI reviews. They have not undergone external peer review. The exact algebra and interval programs verify specified steps. They do not formalize the continuum proofs. See the [proof guide](docs/results.md) for assumptions and the [review record](review/dispositions.md) for corrections.

## Research papers and source files

| Start with | What you can learn |
|---|---|
| [One wave and a hidden shape](paper/schiffer.pdf) · [TeX](paper/schiffer-source.zip) | Recognize ellipses and ellipsoids, recover their centers and differences of squared semiaxes, and see the limits of a general reconstruction rule. |
| [Six readings of one wave](paper/one-wave-menu.pdf) · [TeX, engine and checks](paper/one-wave-menu-source.zip) | Find one of 64 walls. See why feedback can have an exponential advantage even with every angle available. |
| [How much detail survives?](paper/wall-detail.pdf) · [TeX and checks](paper/wall-detail-source.zip) | Relate wall resolution to noise, sample count and smoothness. Test the six pairs including a gap below 10⁻⁵⁶. |
| [Four matching readings](paper/four-receivers.pdf) · [TeX and proof checks](paper/four-receivers-source.zip) | Place the fifth receiver, see why finite samples can never certify a ball, and identify the mass moment that changes the answer. |
| [Reading an exterior map](paper/exterior-maps.pdf) · [TeX](paper/exterior-maps-source.zip) | Distinguish rational exterior maps, compare a Laurent map with an algebraic rival, and quantify the loss of resolution for narrow features. |
| [When feedback changes the exponent](paper/power-of-feedback.pdf) · [TeX, controller and checks](paper/power-of-feedback-source.zip) | Realize finite-dimensional linear decisions in a nonlinear tank. Test the two patterns and quantify how the result transfers to heat and acoustic sources. |
| [One disk or two?](paper/one-or-two.pdf) · [TeX and proof checks](paper/one-or-two-source.zip) | Find the hardest spacing, compute the price of feedback, and use the [controller](inverse_physics/feedback.py) to resolve a split. |
| [One-sided recognition](paper/one-sided.pdf) · [TeX](paper/one-sided-source.zip) | Use a size bound on just one candidate. See why a very long connected object can still pass a test based on a positive potential. |
| [One more measurement](paper/second-look.pdf) · [TeX](paper/second-look-source.zip) | Discover when feedback changes what can be measured. Try the heat-flow experiment, then see how choosing the receiver phase changes the noise threshold in scattering. |
| [One noisy wave](paper/one-tone.pdf) · [TeX](paper/one-tone-source.zip) | Follow paths from infinity, learn why a guard band matters and see how one extra low-frequency amplitude can control all compatible shapes in a compact family. |
| [Two drives, four electrodes](paper/two-drives.pdf) · [TeX](paper/two-drives-source.zip) | Compare a rough conductor before and after an interior increase. Two fixed power measurements control the largest normalized boundary signal. |
| [One electrical current](paper/one-current.pdf) · [TeX](paper/one-current-source.zip) | Recover an unknown planar tank of unit conductivity from arclength-labelled voltages. See how the number of readings and the noise determine the best possible area error. |
| [Two metal terminals](paper/contact-scan.pdf) · [TeX](paper/contact-scan-source.zip) | Recover 28 effective conductances from 28 switched powers. See why doubling a contact step distinguishes two shapes that defeat every mask at the first step. |
| [Full inverse physics manuscript](paper/inverse-physics.pdf) | Work through the experiment-selection principle, inverse scattering, electrical resolution, adversarial examples, estimates with errors, adaptive decisions and physical measurements. |

The [engine guide](docs/engine.md) shows how to program an experiment and connect a forward simulator. The original code and documentation are MIT licensed. [Data and dependency terms](THIRD_PARTY.md) apply separately.

## More experiments to try

Inside the extracted project open [demo/index.html](demo/index.html) in a modern browser. All thirteen views share the same offline file.

1. In **Blind tank**, inspect the predictions before taking a measurement. Ask about count, then refine the location. Reduce the available electrodes or try the sample outside the model library. With no compatible world the engine rejects the model.
2. In **Resolution**, switch from a dipole to the mixed current. The two prediction intervals separate at the original error level. Increase the error until they touch.
3. In **Wave imaging**, start with the held-out shape, reveal its reference, enable error of one part in ten million, and move the harmonic cutoff between 12 and 20. Extra modes can ruin a good reconstruction. Switch to the frequency slope to see the free-region paths. They can account for most of the energy while missing area.
4. In **External probe**, first take an unmodified backscatter reading. Move the probe to the predicted best angle and repeat. Two translated disks that agree in intensity now separate. This demonstration uses one real intensity detector.
5. In **Two wires**, complete a 28-reading scan of an eight-site network. Select a site to inspect the recovered response after interior nodes have been eliminated.
6. In **Tank shape**, change the voltage count or switch to the independent triangle solver. The app recomputes the wall from the raw trace in JavaScript. Reveal the true outline. Try **Test a hidden area difference** and double the resistance step. The latter example is a separate experiment with unknown arclength.
7. **Phase** distinguishes a single receiver from a full angular pattern. **Real data** replays four measured water tanks. **Adaptive tests** searches a passive resistance chain with noisy voltage taps.

The simulated data and reference images are bundled for inspection and scoring. The experiment policies operate on the prediction library and past readings. The user interface is a reproducible simulation, not a secure blinding mechanism or hardware driver.

## Use the engine

Python 3.10 or later suffices for these commands. In a full Open Mathematics checkout first change to the problems/inverse-physics directory. In a standalone download run from the extracted project root.

~~~sh
python3 -B -m inverse_physics examples/bridge.json --fixed
python3 -B -m inverse_physics examples/bridge.json --observe tap4 1/4 --fixed
python3 -B -m inverse_physics examples/thermal.json --pair star triangle
python3 -B -m inverse_physics examples/disks.json --fixed --pair one two
python3 -B -m inverse_physics examples/rod.json --fixed
python3 -B proofs/shift.py
python3 -B proofs/ball.py
python3 -B proofs/noisy_wave.py
~~~

The eight-edge chain takes three adaptive taps or seven fixed ones. After tap 4 reads 1/4, edges five through eight remain. The minimax next tap is 6. The thermal example compares two networks that agree at every static terminal. The disk example encloses an infinite series with exact rational bounds. The ball verifier uses integer intervals and no scientific libraries. The [noisy waveform certificate](proofs/noisy_wave.json) bounds every compatible radial wall within 0.00223532 of a fitted circle after 32 receiver measurements under its stated continuation prior. The complete size sweep is a separate, slower check in [equator.py](proofs/equator.py).

For the numerical solvers install the optional dependencies in a virtual environment. The core remains usable without them.

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e '.[solvers]'
python -B -m unittest discover -s tests -v
node tests/ui.test.cjs
~~~

The CLI returns the full compatible subset, reports valid for all survivors, the next experiment and predictions before the reading. With a supplied pair it returns the cheapest permitted test guaranteed to separate them, if one exists. Cost and accuracy are meaningful only for the supplied model, permitted actions and error sets. General minimax planning is exponential. See [engine and protocols](docs/engine.md) and the [reproduction guide](docs/reproduce.md).

## The mathematical instrument

For each experiment collect every group of physical worlds that can still give one common reading. This is the nerve of the possible observation sets. Collect the corresponding groups that can accept a common report. A report can be a number within tolerance, a component count or a full reconstruction. Stop when the survivors can accept one common report. Otherwise search for a test that breaks a remaining incompatibility. The method retains groups because pairwise agreement can fail to imply joint agreement.

| Question | Result in this project | Boundary of the claim |
|---|---|---|
| Can a single plane wave identify the object? | A residual set of shapes works simultaneously for every direction and frequency. All ellipses and ellipsoids have an analytic recognition theorem. There are also analytic neighborhoods around planar ellipses and spatial balls. Separate interval checks run through kR = 16 for disks and balls. | A residual set can omit exceptions. A separate probability-one theorem allows a small known deformation of the target. There is no theorem here for every prescribed shape. |
| Can one exposure compress two? | For each fixed object, a single known mixture with a second direction is identifying outside finitely many exceptional directions and then countably many exceptional coefficients. | The coefficient may be arbitrarily small. Zero is allowed to be exceptional. A randomized experiment for each fixed object does not give a universal deterministic direction pair. |
| Can one current recover an unknown wall? | With a calibrated arclength tape on a homogeneous planar tank, the full voltage trace of one sine drive suffices. Under an H¹ speed bound the worst area error has order m⁻² + ε. | m bounded linear readings with error ε. For unrestricted speed variation in the stated range even a noisy full operator leaves the sharp prior area interval unresolved. |
| How many contact controls are needed? | A single strip height recovers local response and contact for the exact planar model. Two calibrated heights also stabilize the physical boundary measure when lengths are unknown. | The continuum results require indefinitely fine masks and concern boundary quantities. The 28-power count applies to an eight-site network. |
| What new information forces a decision? | Full frequency slope separates all collisions to first order and supplies a current for tracing the exterior. On a fixed exact fiber, almost every additional real quadrature with suitable detuning suffices. | Exact data and analytic continuation are required for the transport theorem. The good scalar choice can depend on the first pattern. |
| How much does noise destroy? | Without geometric control, the minimax error for volume is half the bounding-ball volume even with a compact frequency band at positive absolute error. With a quantitative inner continuation prior there is a matching resolution exponent and a finite-aperture design. | The prior cannot be inferred just from C² smoothness. |
| When can one disk imitate two? | In a centered unit tank at fixed positive polarization p and small equal radius a, the hardest operator gap against any single disk is asymptotic to √(6√3) p^(3/2) a³. The hardest half-spacing is proportional to √a. | The exact constant concerns a continuum power budget. It is not asserted for an arbitrary electrode array. |
| What if the outline is free? | A disk and two convex pieces at the same known contrast can match an entire finite electrode matrix, area and centroid exactly. | Fixed planar complete electrodes with a gap. The theorem permits a thin split and adjusted outlines. Two circles obey separate bounds. |
| When does feedback help? | Exact minimum costs on finite libraries. An exponential separation on a passive chain. A finite-state transport example with no winning fixed schedule. | Resettable adversarial errors, history-dependent dynamics, and independent Gaussian shots have distinct decision rules. |

## Evidence and limits

- [Arithmetic certificates](proofs/ball.py) and [rational electrical solver](inverse_physics/certified.py) check specified inequalities. The PDE proofs are human-readable mathematics. No machine formalization of the full paper is claimed.
- [Withheld wave tests](benchmarks/maps.json) use a different forward solver from the inverse model. A local adaptive design improved the wall estimate over one fixed extra receiver in only three of 16 trials. A later [retry experiment](benchmarks/restart.json) reuses the same eleven readings. It changed one of 16 new in-family fits and reduced the worst sampled wall error from 1.525 to 0.0125. Four controls outside the fitted family still gave larger errors.
- [Independent electrical discretizations](benchmarks/cross_solver.json) compare a circular expansion with electrode panels against linear triangles with perturbed geometry, contacts and material values. The synthetic allowance is empirical. An unmodeled object can survive if it happens to resemble a catalog entry.
- [Water-tank replay](benchmarks/tank_comparison.json) uses 12 drives designed from the water reference, with 496 held-out voltage changes per phantom. Mean relative error was 19.43% versus 22.47% for 128 random equal-budget designs. One of the four phantoms favored random choice. These are existing measurements, with no live acquisition.
- [Wave imaging](benchmarks/flow.json) uses independently fitted sources and a different inverse expansion. A poorly chosen cutoff fails. [Cutting the disk](benchmarks/cut.json) includes fixed-geometry transfer to finer meshes, on which the low residual of the fitting mesh does not persist.
- [LIGHTCONE](inverse_physics/lightcone.py) is optional. Nine small port transfers were compared with a separate sparse Maxwell assembly. This is an interoperability check on a discrete model.
- [Review record](review/dispositions.md) lists bounded fresh-context AI reviews and follow-up changes. There has been no external peer review or submission.

The [license](LICENSE) covers the project's software and documentation subject to [third-party notices](THIRD_PARTY.md). The raw measurement files, LIGHTCONE and third-party runtimes are separate.
