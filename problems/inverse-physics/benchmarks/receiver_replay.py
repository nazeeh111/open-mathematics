"""Generate and interrogate independent combined-field measurements.

Run python -m benchmarks.receiver_replay to replay the archived data, or
append --generate PATH for a complete solver run into a new JSON file.
This check is independent of the integer proof's outgoing trial coefficients.
"""

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

from inverse_physics.receivers import ReceiverPlan, WallSearch

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "benchmarks/receiver_readings.json"


def generate(plan, verbose):
    import numpy as np

    from inverse_physics.layers import far_field

    from .receiver_check import complex_vector, walls

    # Read only geometry. Translated grids are deliberately distinct from
    # the grids of the two comparison sweeps. No test is used for fitting.
    obj = json.loads((ROOT / "proofs/receivers-input.json").read_text())
    count = 960
    angle = np.array([float(t.angle) for t in plan.tests]) * 2 * np.pi
    values = []
    worst = 0.0
    for j, wall in enumerate(obj["walls"], 1):
        z = complex_vector(wall, obj["wall_scale"])
        modes = np.arange(-obj["m"], obj["m"] + 1)
        shift = np.pi / count
        phase = np.exp(1j * shift)
        geometry = tuple(phase * row for row in walls(z * np.exp(1j * modes * shift), count))
        f, res = far_field(
            plan.wavenumber, 0.0, angle, [geometry], coupling=0.875 * plan.wavenumber
        )
        worst = max(res, worst)
        values.append([[float(y.real), float(y.imag)] for y in f])
        if verbose:
            print("wave", j, flush=True, file=sys.stderr)
    return dict(
        nodes=count,
        offset_cells=0.5,
        coupling_ratio=0.875,
        incident_radians=0,
        angle_turns=[str(t.angle) for t in plan.tests],
        max_relative_linear_residual=worst,
        readings=values,
    )


def audit(plan, data):
    if (
        data["angle_turns"] != [str(t.angle) for t in plan.tests]
        or len(data["readings"]) != plan.count
        or data["incident_radians"] != 0
        or data["max_relative_linear_residual"] > 1e-10
    ):
        raise ValueError("unexpected measurements or failed forward solve")
    runs = 0
    total = 0
    max_length = 0
    largest = F(0)
    # The noise directions hit the boundary of the prescribed disk.
    directions = ((5, 0), (3, 4), (-3, 4), (-5, 0), (-3, -4), (3, -4), (0, 5), (0, -5))
    for label, readings in enumerate(data["readings"], 1):
        if len(readings) != len(plan.tests):
            raise ValueError("missing angle")
        for j, (x, y) in enumerate(readings, 1):
            u, v = plan.predict(j, label)
            d2 = (F(x) - u) ** 2 + (F(y) - v) ** 2
            if d2 > plan.error**2:
                raise ArithmeticError("independent solver exceeded the listed radius")
            largest = max(largest, d2)
        for eps in plan.interval:
            for shift in range(len(directions)):
                search = WallSearch(plan, eps)
                while search.identified is None:
                    t = search.propose()
                    x, y = readings[t.split - 1]
                    a, b = directions[(shift + 3 * len(search.history)) % len(directions)]
                    search.observe(t.split, (F(x) + a * eps / 5, F(y) + b * eps / 5))
                    if label not in search.survivors or len(search.history) > 6:
                        raise ArithmeticError("misidentification")
                total += len(search.history)
                runs += 1
                max_length = max(max_length, len(search.history))
    return dict(
        replays=runs,
        identified=runs,
        used=total,
        longest=max_length,
        max_scaled_prediction_difference=float(largest * plan.scale**2) ** 0.5,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--progress", action="store_true")
    args = parser.parse_args()
    plan = ReceiverPlan.read(ROOT / "proofs/receiver-plan.json")
    if args.generate:
        if args.generate.exists():
            parser.error("provide a new path")
        measurements = generate(plan, args.progress)
    else:
        measurements = json.loads(ARCHIVE.read_text())
    result = audit(plan, measurements)
    if args.generate:
        with args.generate.open("x") as f:
            json.dump(measurements, f, separators=(",", ":"))
            f.write("\n")
    print(json.dumps(result, indent=2))
