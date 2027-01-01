"""A single pair of conductors, two complete strategies and two possible endings.

All issued powers are enclosed for the true nonlinear transmission problem.
A common reply must fit both enclosures including the whole remainder bound.
The last measurement in each replay admits two disjoint answers.
"""

import argparse
import json
from copy import copy
from fractions import Fraction as F
from pathlib import Path

from inverse_physics.band_solver import PowerSeries
from inverse_physics.bands import DELTA, GAMMA, NOISE, BandExperiment, hull, unit_circle

BASE = Path(__file__).resolve().parent
WORLDS = ((0, 1, 0, 0), (0, 0, 0, 1))
TICKS = 10**12


def tick(z):
    return round(z * TICKS)


def _pilot(drive):
    phase = next(a for a in drive.phases if a is not None)
    a, b = unit_circle(phase)
    # Choose an answer between the extrema of three ideal possible readings.
    # The actual error check below uses the full PDE enclosure for both disks.
    extra = F(39999, 40001) * a + F(400, 40001) * b
    return (min(0, b, extra) + max(0, b, extra)) / 2 - DELTA


def trial(adaptive, solutions):
    controller = BandExperiment(adaptive=adaptive)
    rows = []
    log = []
    peak = F(0)
    narrowest = F(2)
    radius = max(m.radius for m in solutions) / GAMMA
    assert radius < F(11, 10**19)
    for step in range(1, controller.budget + 1):
        drive = controller.next_drive()
        weights = drive.weights
        values = [sum(m.contributions(weights)) / GAMMA for m in solutions]
        if adaptive:
            log.append(
                dict(
                    step=step,
                    stage=drive.stage,
                    weights=list(map(str, weights)),
                    phases=[None if x is None else str(x) for x in drive.phases],
                    arc_before=[list(map(str, hull(v))) for v in controller.survivors],
                    cells_removed=list(controller.index),
                )
            )
        a, b = values
        last = step == controller.budget
        if last:
            # .999/sqrt(2) is the true normalized radius. Compare by squaring.
            margin = abs(a - b) - 2 * radius
            assert margin > 0 and margin**2 > 2 * F(999, 1000) ** 2
            endings = []
            for truth, z in zip(("low", "high"), values, strict=True):
                reply = tick(z)
                assert abs(F(reply, TICKS) - z) + radius < NOISE
                # Copy only the mutable state touched by observe.
                final = copy(controller)
                final.history = controller.history.copy()
                final.index = controller.index.copy()
                assert final.observe(F(reply, TICKS) * GAMMA) == truth
                endings.append(reply)
            rows.append([tick(a), tick(b), None])
        else:
            raw = _pilot(drive) if None in drive.phases else (a + b) / 2
            reply = tick(raw)
            error = max(abs(F(reply, TICKS) - z) for z in values) + radius
            assert error <= NOISE, (step, float(error))
            peak = max(peak, error)
            narrowest = min(narrowest, 2 * NOISE - abs(a - b) - 2 * radius)
            assert controller.observe(F(reply, TICKS) * GAMMA) is None
            rows.append([tick(a), tick(b), reply])
    assert narrowest > 0
    assert len(controller.history) == controller.budget - 1
    return dict(
        budget=controller.budget,
        common=len(controller.history),
        maximum_common_error_ceiling=-((-peak * TICKS) // 1),
        minimum_overlap_floor=narrowest * TICKS // 1,
        final_gap_floor=margin * TICKS // 1,
        final_replies=endings,
        readings=rows,
        design=log if adaptive else "fixed_drive(i), i = 0, ..., 1971",
    )


def run():
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    assert 2 * NOISE**2 < F(999, 1000) ** 2
    sol = tuple(PowerSeries.for_world(x, 3) for x in WORLDS)
    for x, series in zip(WORLDS, sol, strict=True):
        for i in range(5):
            for j in range(5):
                target = GAMMA * x[i + j - 1] if (i == 0) != (j == 0) else 0
                assert series.terms[0][i][j] == target
    data = dict(
        worlds=WORLDS,
        series_order=3,
        units="Integer ticks, one tick is Gamma/10^12 of raw power",
        columns=["low midpoint", "high midpoint", "common reply or null on last shot"],
        unit=str(GAMMA / TICKS),
        normalized_scale=TICKS,
        error_limit="Gamma * 0.999 / sqrt(2)",
        safe_normalized_noise=str(NOISE),
        prediction_radius_ticks=1,
        midpoint_note="One tick covers both rounding and the series tail.",
        normalized_tail=str(sol[0].radius / GAMMA),
    )
    for key, active in (("adaptive", True), ("fixed", False)):
        d = data[key] = trial(active, sol)
        print(key, {k: v for k, v in d.items() if k not in ("readings", "design")}, flush=True)
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.write:
        (BASE / "bands.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
