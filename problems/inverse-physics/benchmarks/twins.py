"""Offline lab measurements for the four-angle example and forward comparisons.

The module evaluates the trial pressures and also re-solves the exterior
problem by independent layer-potential quadrature. The existence certificate
of the exact matching obstacle is a separate integer program.
"""

import argparse
import json
from pathlib import Path

import numpy as np

from inverse_physics.layers import far_field
from inverse_physics.maps import wall

from .impostor import analytic

BASE = Path(__file__).resolve().parent
K = 3.5
SAMPLED = [20, 75, 145, 235]


def trial(rec, angles):
    v = np.array(rec["parameters"], float)
    weights = np.array(rec["strengths"], float)[:, 0, :]
    rho = float(rec["source_radius"])
    shape = v.copy()
    shape[2] *= rho
    for j in range(3, len(v), 2):
        shape[j : j + 2] /= rho ** (j // 2)
    source = wall(shape, len(weights))[0]
    kernel = np.exp(-1j * K * (np.exp(-1j * angles[:, None]) * source).real)
    prediction = (1 + 1j) / np.sqrt(16 * np.pi * K) * kernel @ (weights[:, 0] + 1j * weights[:, 1])
    return v, prediction


def values(z, n=12):
    return np.c_[z.real, z.imag].round(n).tolist()


def run():
    data = json.loads((BASE.parent / "proofs/twins-input.json").read_text())
    theta = np.arange(360) * np.pi / 180
    disk, first = trial(data["disk"], theta)
    rival, second = trial(data["rival"], theta)
    gap = abs(first - second)
    control = analytic(K, 0, theta, disk[2])
    calc = []
    for n in (144, 288):
        pattern, error = far_field(K, 0.0, theta, [wall(rival, n)])
        calc.append(
            dict(
                sites=n,
                linear_residual=error,
                trial_difference=float(np.max(abs(pattern - second))),
                four_angle_gap=float(max(abs(pattern - control)[SAMPLED])),
            )
        )
    assert max(abs(control - first)) < 1.0e-11
    assert max(c["trial_difference"] for c in calc) < 1.0e-11
    assert max(gap[SAMPLED]) < 1.0e-11
    assert np.argmax(gap) == 338 and gap[338] > 0.053
    result = dict(
        k="7/2",
        disk_radius="4/5",
        first_angles=SAMPLED,
        receiver_menu="degree steps from zero through 359",
        display_radius=1.0e-7,
        selected=int(np.argmax(gap)),
        disk=values(first),
        rival=values(second),
        outline=values(wall(rival, 360)[0], 10),
        disk_series_error=float(max(abs(control - first))),
        layer_potential=calc,
    )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = run()
    print("Series against disk trial", data["disk_series_error"])
    print("Independent layer solves", data["layer_potential"])
    if args.write:
        (BASE / "twins.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
