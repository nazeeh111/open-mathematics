# Programming inverse experiments

The engine separates the useful physical claim from the numerical model. A **world** contains everything fixed throughout the interrogation, including persistent calibration, boundary geometry and instrument parameters. A **report** is what the user will accept. Two different worlds can accept the same report. A **test** maps each world to the set of measurements it permits.

## How small a change will suffice?

[Excursion](../inverse_physics/excursion.py) accepts exact baseline vectors and scalar response slopes for a finite set of actions. It returns the critical **noise diameter** for any number of additional shots. Suppose a small change h gives an action response equal to a known baseline term plus h times the supplied slope, up to a uniform remainder smaller than order h. If the baseline error is negligible compared with h, divide the new absolute error by h and double it. Below the reported width the decision is possible for sufficiently small h. Above it an adversary can defeat it. Equality can depend on the remainder. Zero width gives no positive margin on this scale.

~~~python
from inverse_physics.excursion import Excursion

model = Excursion(
    reports={x: x for x in "abcd"},
    baseline=dict(a=0, b=0, c=1, d=1),
    slopes={"u": dict(a=0, b=1, c=0, d=0), "v": dict(a=0, b=0, c=0, d=2)},
)
assert model.width(1) == model.width(2, fixed=True) == 1
assert model.width(1, fixed=True) == 0
lab, state = model.policy("1/4", observed_baseline=1)
assert lab.adaptive(state).tests == ("v",)
state = lab.observe("v", (1, "7/4"), state)
assert lab.names(state) == ("d",)
~~~

For baseline 0 use action u. For baseline 1 use v. Choosing either test before seeing the baseline leaves two possible worlds together. The executable slope model repeats the exact baseline coordinates before the scalar in every response vector. The finite-step test below includes the physical remainder directly.

### Measure heat flow along a rod

[The rod model](../inverse_physics/thermal.py) uses the unit-length rod of [the proof](../paper/thermal.tex). A hidden slot contains one extra unit of heat capacity. The left end is heated exponentially, the right end insulated. A sensor reads one flux. The rate h sets the size of the new signal. The absolute noise allowance is the specified ratio times h.

~~~python
from inverse_physics.thermal import rod_instrument, rod_slopes

lab = rod_instrument(7, step="1/128", ratio="1/8", median_known=True)
assert lab.adaptive().tests == ("mid4",)
assert lab.fixed().tests == ("mid2", "mid4", "mid6")
assert rod_slopes(7).width(2) * 2 == 1
print(lab.predict("mid4"))
~~~

Here mid4 measures through the center of slot 4, where the known profile has half its extra capacity on each side. The predicted boxes include measurement error and a rigorous allowance for departures from linear response. With unknown profiles, use the gap menu by leaving median_known false. The counts for this menu attain the lower bounds against all continuously placed sensors in the stated small-step regimes. Outside those regimes the program still uses safe intervals but the counts only optimize the finite box model.

## Test two continuous families inside a known disk

[BandExperiment](../inverse_physics/bands.py) selects a current based only on its previous readings. Each drive exposes five rational weights. Multiply by the corresponding cosine modes starting at order one, sum, then divide by √(2π). The controller expects the raw loss relative to the known reference. The following replay decodes the stored integer powers and tries the second ending.

~~~python
import json
from fractions import Fraction
from pathlib import Path
from inverse_physics.bands import BandExperiment

data = json.loads(Path("benchmarks/bands.json").read_text())
test = BandExperiment()
trial = data["adaptive"]
for row, expected in zip(trial["readings"], trial["design"], strict=True):
    drive = test.next_drive()
    assert list(map(str, drive.weights)) == expected["weights"]
    ticks = row[2] if row[2] is not None else trial["final_replies"][1]
    test.observe(ticks * Fraction(data["unit"]))
assert test.verdict == "high" and len(test.history) == 45
~~~

Change the ending index to zero to get `low`. For the fixed list use `BandExperiment(adaptive=False)` and iterate over `data["fixed"]["readings"]`. The [exact solver](../inverse_physics/band_solver.py) accepts a four-vector of rational coefficients of norm at most one in `PowerSeries.for_world(x, order=3)`. Its `enclosure(drive.weights)` returns lower and upper power changes. All angular positions in this controller are measured in turns. The final scan's `cells()` gives the remaining lists of closed angular cells. A cell may wrap past one turn. The theory assumes one of the two specified bands. See the [finite theorem](../paper/power-small.tex) and the [replay code](../benchmarks/bands.py).

## Choose a current to distinguish one disk from two

[SplitExperiment](../inverse_physics/feedback.py) operates on a continuum of possible disks. It needs the radius and polarization of each member of the hypothesized pair and the fractional margin η below the limiting noise diameter. The [model and proof](../paper/one-or-two.pdf) define the units and the permitted parameter regime. Both strategies receive exactly one scalar after each drive. Here is a complete replay using raw power losses.

~~~python
import json
from pathlib import Path
from inverse_physics.feedback import SplitExperiment

trace = json.loads(Path("benchmarks/feedback.json").read_text())["traces"]["pair-feedback"]
test = SplitExperiment(1e-7, 0.5, 0.001, adaptive=True)
for step in trace["steps"]:
    current = test.next_drive()
    assert current.label == step["drive"]
    test.observe(step["raw_reply"])
assert test.verdict == "pair" and len(test.history) == 26
~~~

Each current has three pairs of cosine and sine coefficients in the real orthonormal basis. Divide the trigonometric sum by √π. Phases are radians in doubled-angle coordinates. Return the loss relative to the unit background in the original power units. The controller normalizes it after the nine opening shots. Query `next_drive()` again only for a new reading. It returns `None` after the decision. The controller assumes a member of one of the two specified classes. An answer for an out-of-class sample has no guarantee.

The [precision checks](../tests/test_feedback.py) reject some radii in the mathematical regime. For instance at radius 10⁻¹⁸ a double can round away the entire useful deviation from the raw baseline. Both setup and direct opening tests screen the spacing of representable powers against the signal scale. These guards cannot certify every floating-point decision. A rigorous instrumental application would have to budget calibration and arithmetic errors too.

## Resettable experiments

~~~python
from inverse_physics import Experiment, Instrument, scalar_reports

resistance = {"left": "1", "right": "8/5", "spare": "17/10"}
reports = scalar_reports(resistance, "1/10")
probe = Experiment.simulate("ohms", 2, resistance, lambda r: r, "1/20")
lab = Instrument(reports, [probe])
state = lab.full
action = lab.adaptive(state).tests[0]
print(lab.predict(action, state))
state = lab.observe(action, "33/20", state)
print(lab.names(state), lab.accepted(state))
~~~

The reading touches the two closed intervals. Both the right and spare worlds survive. Their resistance difference is small enough for a common report. The scalar report generator keeps a finite complete list of lower endpoints. If any common number exists the largest lower endpoint works, even if it is outside the library of physical hypotheses.

Each Experiment has a positive cost and exactly one closed rational Box per world. The following JSON is a complete library. Either outcome is two-dimensional. Two real coordinates can encode real and imaginary parts of a port voltage. A rectangular error model differs from a Euclidean ball.

~~~json
{
  "reports": {"A": ["left"], "B": ["right"]},
  "experiments": [
    {"name": "port", "cost": "3/2", "boxes": {
      "A": [["0", "0"], ["1/10", "1/10"]],
      "B": [["1/5", "0"], ["3/10", "1/10"]]
    }}
  ]
}
~~~

Use string fractions or decimal strings for exact input. A Python float is converted through its decimal string. That does not rigorously enclose a numerical forward solution. If using generated values, bound discretization, model, calibration and measurement error before assigning physical meaning to the boxes.

| Operation | Meaning |
|---|---|
| Instrument.from_dict(spec), lab.encode() | Read and write the portable table. Order of worlds determines internal bit positions. |
| lab.names(state), lab.accepted(state) | Compatible worlds and common reports. A nonempty list of reports is a valid stopping condition. |
| lab.predict(name, state) | Predicted intervals or boxes for all surviving worlds before the measurement. |
| lab.observe(name, value, state) | Return a new state. An inconsistent value raises ValueError without mutating the prior state. |
| lab.adaptive(state) | Exact worst-case cost and the first action. Call again after each reply. |
| lab.fixed(state) | Cheapest list that works before receiving any new answers. |
| lab.cheapest_pair(left, right) | Minimum-cost disjoint boxes, with signed gap and both predictions, or None. |
| lab.obstruction_witness(state) | An incompatible group and a simultaneous reply for every experiment, when identification is impossible. |
| lab.greedy(state) | One-step guaranteed eliminations per cost. This heuristic can waste tests on differences irrelevant to the report. |

In JSON a plan with possible false has null cost. A possible plan with cost zero is a decision already supported by the evidence. A failed update is model rejection. It must not be treated as successful identification. The offline instrument uses floating point on a calibrated stored library. The Python core uses rational arithmetic. These agreement checks do not turn the calibrated allowances into theorems.

In the resettable model successive errors can be adversarial and independent in the sense of a Cartesian product of possible outcomes. A fixed bias belongs in the world. Duplicating a test cannot shrink its worst-case interval. Competing nuisance hypotheses that need to stay consistent across tests must be separate worlds.

## Hidden state and irreversible experiments

~~~python
from inverse_physics.dynamics import tracer

process = tracer(3)
belief = process.initial
print(process.plan(belief), process.plan(belief, fixed=True))
for symbol in "101":
    action = process.plan(belief).tests[0]
    print(action, process.predict(belief, action))
    belief = process.observe(belief, action, symbol)
print(process.accepted(belief))
~~~

The tracer passes a different junction on each tick. A hit tells which branch it took. A miss means the detector was elsewhere. At depth three an adaptive observer wins in three ticks. A prewritten schedule cannot observe both members of every sibling pair. The general Dynamics input comprises one initial state per world, report sets, costs and a list of tuples (world, state, action, observed symbol, next state). Multiple tuples can describe a disturbance. Any action has to be legal in every surviving state. The fixed solver requires one common action sequence valid over every path through the final action.

## Random errors

The proved binary Gaussian optimum assumes a hard budget on every path, identical positive definite covariance in the two worlds and independent shots. The implementation accepts integer costs and standard deviations for independent coordinates. Whiten a known correlated covariance first. See [gaussian.py](../inverse_physics/gaussian.py). This model permits repetition. The algorithm is an integer budget recurrence on squared statistical distance. The finite exact cost code uses a different error model.

## PDE modules

- [certified.py](../inverse_physics/certified.py) encloses collinear pair power by exact arithmetic, including the discarded angular tail. [continuous.py](../inverse_physics/continuous.py) subdivides collinear parameter boxes. A box left on a budget cutoff remains possible. Returned hulls can include points for which feasibility is unknown.
- [spread.py](../inverse_physics/spread.py) estimates variance and bounds spacing from six power readings, eliminating the leading translation term. [fourier.py](../inverse_physics/fourier.py) tests negative Fourier content of combined complex voltages.
- [eit.py](../inverse_physics/eit.py) and [fem.py](../inverse_physics/fem.py) are distinct forward discretizations. Disk contrast is conductivity minus one. Coordinates and contact scalings are normalized to the unit tank. Voltages are in a mean-free gauge.
- [waves.py](../inverse_physics/waves.py) computes complex far fields for balls and by point-source collocation. [flow.py](../inverse_physics/flow.py) reconstructs a field and its slope from equally spaced planar receivers starting at angle zero. The number of samples must exceed twice the harmonic cutoff. A known source phase and spatial origin are essential. The slope term includes the frequency dependence of the outgoing basis.
- [networks.py](../inverse_physics/networks.py) evaluates small resistor networks and Laplace-domain thermal systems using exact elimination.

## Fit one wave with an ellipse prior

The [acoustic record](../benchmarks/ellipses.json) supplies 192 point-source measurements. Use only the frozen 12-point selection in the fit. The initial guess is part of this local test. A different initial guess can encounter a different minimum.

~~~python
import json
from pathlib import Path
import numpy as np
from inverse_physics.ellipses import fit_ellipse
from inverse_physics.waves import circle

record = json.loads(Path("benchmarks/ellipses.json").read_text())
idx = record["train_indices"]
angle = record["incidence"]
z = np.array(record["first_samples"])[idx]
fit, rms = fit_ellipse(record["k"], [np.cos(angle), np.sin(angle)],
    circle(192)[idx], z[:, 0] + 1j*z[:, 1], record["ellipses"][0]["initial"])
print(fit, rms)
~~~

The fitted vector contains the center, two decreasing positive semiaxes and orientation in radians. The complex amplitude and derivative use the outgoing convention in [waves.py](../inverse_physics/waves.py). Ellipse fitting requires NumPy and SciPy. The [solver](../inverse_physics/ellipses.py) checks a radial Wronskian and integrates the differential equation to repair certain cancelling values. This does not remove errors at arbitrary frequency or eccentricity. The 180 remaining receiver directions and the unsampled wall defects are evaluated by [the benchmark](../benchmarks/ellipses.py).

## Fit a general planar outline and predict the next reading

A Laurent map represents the outside of the body by a circle coordinate. The [map module](../inverse_physics/maps.py) takes a real coefficient array in the order horizontal and vertical translation, scale, then real and imaginary parts of each negative power. A weighted coefficient budget keeps the numerical candidates regular and ensures the interior sources stay inside. Here is a replay of the eleventh-to-twelfth reading decision. All angles in the API are in radians and indices start at zero.

~~~python
import json
from pathlib import Path
import numpy as np
from inverse_physics.maps import guarded_fit, propose

data = json.loads(Path("benchmarks/maps.json").read_text())
s = data["settings"]
case = data["cases"][13]
menu = 2*np.pi*np.arange(s["full_grid"])/s["full_grid"]
menu = menu[::s["available_stride"]]
used = s["initial"]
pairs = np.array(case["decision"]["observations"])[used]
readings = pairs[:, 0] + 1j*pairs[:, 1]
v, history, audit = guarded_fit(
    s["k"], s["incident"], menu[used], readings,
    order=s["mfs_order"], noise=s["noise_modulus"],
    steps=s["max_iterations"], trigger=.01, trust=.18,
)
design = propose(s["k"], s["incident"], menu, v, used, order=s["mfs_order"])
i = design["index"]
assert i not in used
print(audit["chosen"], history[-1]["residual"], i, design["predicted"][i])
print("Measured afterwards", complex(*case["decision"]["observations"][i]))
~~~

The retry uses a bank of translated disks and ellipses, followed by short coefficient steps. The measured residual selects between fits. No withheld readings enter that decision. The original [benchmark](../benchmarks/maps.py) used the unguarded fit. The proposed angle minimizes the trace of a regularized parameter covariance in the local linearization. It is a heuristic. Small response residuals can coexist with wrong wall geometry, especially if the assumed degree is too small.

## Identify one of 64 equal-area walls

One plane wave, one receiver moved after each answer, and one hidden label. The immutable [plan](../proofs/receiver-plan.json) stores angles, predicted signals, uncertainty and hard replies. This replay needs only the standard library.

```python
from inverse_physics.receivers import ReceiverPlan, WallSearch

plan = ReceiverPlan.read("proofs/receiver-plan.json")
search = WallSearch(plan)
while (t := search.propose()) is not None:
    forecasts = {i: plan.predict(t.split, i) for i in search.survivors}
    reading = plan.witness(t.split, 47)
    search.observe(t.split, reading)
    print(t.angle, len(search.survivors))
assert search.identified == 47
assert plan.separator(47, 48).split == 47
```

A setting is indexed by the last label on its first side. The angle is a fraction of a full turn measured counterclockwise from the incoming direction. Each forecast and observation is the real and imaginary pair in raw far-field units. Supply integers or exact fractions when reproducing a boundary decision. The numerical disk around each center has radius `plan.error`. The instrument error is separate. The default is the largest verified radius. Use `plan.interval` for both endpoints.

Replace the witness call with the actual pair to condition on a measurement. A reply outside every remaining disk raises an error without changing the history. A survivor has passed the conservative enclosure tests. A narrower enclosure could still exclude it. For a pair and 63 known nonnegative costs, `plan.separator(a, b, costs)` returns the cheapest listed angle that forces a difference under the noise model. The two sides are separated and each side admits a shared reply, so this finite comparison is exact. It assumes these 63 settings. The proof comparing six adaptive and 63 fixed samples allows arbitrary directions on the entire circle.

The [raw-data replay](../benchmarks/receiver_replay.py) replaces the common replies with independent numerical values perturbed in eight phase sequences. In the lab each projected strip is only a visualization. Elimination uses the full complex pair.

## Recover a wall from measured voltages

The homogeneous planar model assumes known perimeter 2π, known unit conductivity, calibrated arclength labels, no contact layer and the prescribed current density −sin(t). Feed the samples in order from t = 0, omitting the repeated endpoint. A common voltage offset is immaterial. The following inverts a trace obtained with the independent triangular mesh.

~~~python
import json
from pathlib import Path
from inverse_physics.wall import recover

case = json.loads(Path("benchmarks/shape.json").read_text())["cove"]
estimate = recover(case["fem"][-1]["voltages"], cutoff=21)
print(estimate.area, estimate.residual, estimate.boundary[:3])
~~~

The array contains complex points in the recovered arclength frame, up to a rigid motion. The residual is a negative-frequency mismatch in the reconstructed voltage curve. A small residual alone gives no validated error bar. The FFT iteration is local and rejects failed angle ordering, failure to converge and violation of a sufficient injectivity safeguard. The [paper](../paper/one-current.pdf) gives an optimal recovery bound under a stated regularity class.

## Switch the interface

~~~python
import json
from pathlib import Path
from inverse_physics.strip import menu, recover

cases = json.loads(Path("benchmarks/strip.json").read_text())["checks"]
record = next(x for x in cases if x["n"] == 8 and x["split"] == 4)
settings = menu(8, 4)
matrix, currents = recover(8, 4, record["addition"], record["powers"])
print(len(settings), -matrix[0, 1], currents)
~~~

A mask is a half-open interval of zero-based site indices or None for baseline. The first four sites are wired together and so are the last four. The input powers follow the exact menu order. The recovered matrix includes contact impedances. It need not specify the interior graph. [probe.py](../inverse_physics/probe.py) and the separate [point-source validation](../benchmarks/probe_independent.py) show how a known external object changes a backscatter intensity reading. For the continuum unknown-geometry comparison, run the independent [arithmetic check](../proofs/mask.py) and compare with [the simulations](../benchmarks/masks.json).

## LIGHTCONE adapter

The adapter imports the forward package only when MaxwellPorts.from_box is called. The following example uses the geometry and bilinear convention of the integration benchmark.

~~~python
import numpy as np
from inverse_physics.lightcone import MaxwellPorts

ports = MaxwellPorts.from_box(cells=(3,3,3), padding=(3,3,3),
    step=(1.,1.,1.), pml=1, dx=.003, eps=2.8,
    ground=False, parity=(0,0,0))
data = ports.compile(2.5)
drive = np.zeros(ports.compiler.top)
drive[ports.compiler.faces[0].span.stop // 2] = 1
print(ports.observe(data, drive, drive))
~~~

Frequency is in GHz. The geometry spacing here is in metres. The pair of floats returned is the real and imaginary part of the complex bilinear transfer. For a radiated row use compile with broadside=True and omit the receiver. Check current ordering and units for other geometries. See [the full integration test](../benchmarks/maxwell.py) and the recorded [source hashes and comparisons](../benchmarks/maxwell.json). No files in LIGHTCONE are modified.

## Planning at scale

The library supports arbitrary finite forward tables. State masks, overlapping acceptable reports, and exact subset cover can still require exponentially many states. Dynamics may need sets of whole beliefs. For a large continuum problem one needs a verified outer cover, a model-specific enclosure, or an explicit approximation with a validation study. The manuscript gives both a compactness result and a counterexample to unrestricted automatic termination.
