"""Compute the field used by the live demo and the GitHub animation.

A fresh point-source fit generates the physical field on an exterior grid.
Only 12 far-field values were used in the corresponding Mathieu fit. Neither
the field nor the outline is supplied to that fit.
"""

import json
from pathlib import Path

import numpy as np
from scipy import special
from scipy.linalg import lstsq
from scipy.spatial.distance import cdist

from inverse_physics.ellipses import ellipse
from inverse_physics.waves import circle

from .ellipses import PARAMETERS, K, P, rim

BASE = Path(__file__).resolve().parents[1]


def field(n=256):
    data = json.loads((BASE / "benchmarks/ellipses.json").read_text())
    sources = rim(PARAMETERS, 180, 0.82)
    wall = rim(PARAMETERS, 384)

    def matrix(d):
        return 0.25j * special.hankel1(0, K * d)

    weights, _, rank, _ = lstsq(
        matrix(cdist(wall, sources)), -np.exp(1j * K * (wall @ P)), cond=1.0e-13
    )
    assert rank == len(sources)
    h = circle(192)
    far = (
        0.25j
        * np.sqrt(2 / (np.pi * K))
        * np.exp(-0.25j * np.pi - 1j * K * (h @ sources.T))
        @ weights
    )
    y = np.array(data["first_samples"])
    assert max(abs(far - y[:, 0] - 1j * y[:, 1])) < 1.0e-10
    extent = 3.8
    x = np.linspace(-extent, extent, n)
    points = np.stack(np.meshgrid(x, -x), axis=-1).reshape(-1, 2)
    cx, cy, a, b, theta = PARAMETERS
    local = (points[:, 0] - cx + 1j * (points[:, 1] - cy)) * np.exp(-1j * theta)
    outside = (local.real / a) ** 2 + (local.imag / b) ** 2 > 1
    total = np.zeros(n * n, complex)
    ids = np.flatnonzero(outside)
    for use in np.array_split(ids, 32):
        pts = points[use]
        d = K * cdist(pts, sources)
        total[use] = (
            np.exp(1j * K * (pts @ P)) + 0.25j * (special.j0(d) + 1j * special.y0(d)) @ weights
        )
    assert max(abs(total)) < 3
    gain = 50
    assert max(abs(total)) * gain < 127

    def quantize(z):
        return np.rint(z * gain).astype(np.int8).tolist()

    predictions = []
    train_readings = []
    rng = np.random.default_rng(290128)
    training = data["train_indices"]
    validation = sorted(set(range(len(h))) - set(training))
    for item in data["ellipses"][0]["decisions"]:
        c, d, m, l, angle = item["fit"]
        z = ellipse(K, m, l, angle, [c, d], P, h, 20)
        residual = float(np.sqrt(np.mean(abs(z[validation] - far[validation]) ** 2)))
        assert abs(residual - item["holdout_rms"]) < 1.0e-9
        train_values = far[training] + item["error"] * np.exp(
            2j * np.pi * rng.random(len(training))
        )
        train_error = np.sqrt(np.mean(abs(train_values - z[training]) ** 2))
        assert abs(train_error - item["train_rms"]) < 1.0e-8
        train_readings.append(np.stack([train_values.real, train_values.imag], axis=1).tolist())
        predictions.append(np.stack([z.real, z.imag], axis=-1).round(11).tolist())
    return dict(
        n=n,
        extent=extent,
        gain=gain,
        real=quantize(total.real),
        imaginary=quantize(total.imag),
        incident=P.tolist(),
        prediction=predictions,
        train_readings=train_readings,
        training=training,
        description="Exterior pressure for the reference shape. Display values only, excluded from inversion.",
    )


if __name__ == "__main__":
    data = field()
    (BASE / "work").mkdir(exist_ok=True)
    (BASE / "work/preview.json").write_text(
        json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n"
    )
    print(data["n"], len(data["real"]), min(data["real"]), max(data["real"]))
