"""Compare the trial partial waves with independent combined-field data.

Run from the project root with python -m benchmarks.receiver_check.
No angular sample in the second panel belongs to the 8192-point proof grid.
"""

import argparse
import json
import sys
from pathlib import Path

import numpy as np
from scipy.special import hankel1, jv

from inverse_physics.layers import far_field

BASE = Path(__file__).resolve().parents[1]
TABLE = BASE / "proofs/receivers-input.json"


def walls(z, count):
    """Complex planar coordinates, tangent and acceleration, exact Fourier sampling."""
    m = len(z) // 2
    modes = np.arange(-m, m + 1)
    if 2 * m >= count:
        raise ValueError("insufficient angular sampling")
    coeff = np.zeros((3, count), complex)
    coeff[:, modes] = z * (1j * modes) ** np.arange(3)[:, None]
    a, b, c = (np.fft.ifft(coeff) * count).real
    w = np.exp((2j * np.pi / count) * np.arange(count))
    r = np.sqrt(1 + 2 * a)
    dr = b / r
    ddr = c / r - b * b / r**3
    return r * w, (dr + 1j * r) * w, (ddr + 2j * dr - r) * w


def complex_vector(items, denominator):
    a, b = np.array(items, dtype=float).T
    return (a + 1j * b) / float(denominator)


def compare(obj, labels, grids, *, progress=False):
    k, N, L = obj["k"], obj["N"], obj["normalization"]
    # The first panel tests all separating directions. The second panel
    # tests unselected locations with an independent offset and cardinality.
    targets = np.asarray(obj["targets"]) / obj["resolution"]
    other = (np.arange(113) + 1 / 3) / 113
    assert not np.any(other * 8192 == np.round(other * 8192))
    angles = 2 * np.pi * np.concatenate([targets, other])
    fixed = len(targets)
    modes = np.arange(-N, N + 1)
    n = abs(modes)
    waves = np.exp(1j * angles[:, None] * modes)
    ff = (1 - 1j) * ((-1j) ** n) / np.sqrt(k * np.pi) / hankel1(n, k)
    disk = waves @ (ff * (-(1j**n) * jv(n, k)))
    output = []
    for count, coupling in grids:
        near = away = resid = 0.0
        worst = 0
        for label in labels:
            i = label - 1
            a = complex_vector(obj["traces"][i], obj["trace_scale"])
            z = complex_vector(obj["walls"][i], obj["wall_scale"])
            field, residual = far_field(k, 0.0, angles, [walls(z, count)], coupling=k * coupling)
            difference = L * np.abs(field - disk - waves @ (ff * a))
            if difference.max() > max(near, away):
                worst = label
            near = max(near, float(difference[:fixed].max()))
            away = max(away, float(difference[fixed:].max()))
            resid = max(resid, residual)
            if progress:
                print(count, label, near, away, resid, file=sys.stderr, flush=True)
        output.append(
            dict(
                nodes=count,
                coupling_over_k=coupling,
                worst_wall=worst,
                max_scaled_at_splits=near,
                max_scaled_elsewhere=away,
                max_relative_linear_residual=resid,
            )
        )
    return dict(
        incident_radians=0,
        wavenumber=k,
        scale=L,
        split_angles=fixed,
        unselected_angles=len(other),
        wall_numbers=labels,
        comparisons=output,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--table", type=Path, default=TABLE)
    p.add_argument("--pilot", action="store_true")
    p.add_argument("--progress", action="store_true")
    args = p.parse_args()
    table = json.loads(args.table.read_text())
    labels = [1] if args.pilot else list(range(1, len(table["walls"]) + 1))
    grids = (
        [(640, 1.0), (768, 0.75), (896, 1.0), (1024, 1.25), (1280, 1.0)]
        if args.pilot
        else [(896, 1.0), (1024, 1.25)]
    )
    print(json.dumps(compare(table, labels, grids, progress=args.progress), indent=2))
