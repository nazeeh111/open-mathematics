import json
import unittest
from pathlib import Path

import numpy as np

from benchmarks.ellipses import PARAMETERS, K, P, rim
from inverse_physics.ellipses import angular_continuation, ellipse
from inverse_physics.waves import circle, collocation

ROOT = Path(__file__).resolve().parents[1]


class TestEllipse(unittest.TestCase):
    def test_independent_forward(self):
        h = circle(31, 0.173)
        d, info = collocation(
            K,
            P,
            h,
            rim(PARAMETERS, 274),
            rim(PARAMETERS, 147, 0.81),
            rim(PARAMETERS, 275, 1.0, 0.66),
        )
        c = PARAMETERS
        v = ellipse(K, c[2], c[3], c[4], c[:2], P, h, order=22)
        self.assertLess(info["boundary_max"], 1.0e-7)
        self.assertLess(np.max(abs(v - d)), 1.0e-8)

    def test_trace_fit(self):
        doc = json.loads((ROOT / "benchmarks/ellipses.json").read_text())
        y = np.array(doc["first_samples"])
        measured = y[:, 0] + 1j * y[:, 1]
        angles = circle(len(y))
        case = doc["ellipses"][0]
        mask = ~np.isin(np.arange(len(y)), doc["train_indices"])
        for fit in case["decisions"]:
            x, y, a, b, w = fit["fit"]
            estimate = ellipse(K, a, b, w, [x, y], P, angles[mask], 20)
            rms = np.sqrt(np.mean(abs(estimate - measured[mask]) ** 2))
            self.assertAlmostEqual(rms, fit["holdout_rms"], places=10)

    def test_series(self):
        unit = np.exp(2j * np.pi * np.arange(30) / 30)
        d = 3 + unit**2 - 2j / unit
        z = np.array([1.0, 2.0, 0.5j])
        values, gain = angular_continuation(d, 2, z)
        np.testing.assert_allclose(values, 3 + z**2 - 2j / z, atol=1.0e-12)
        self.assertGreater(gain[-1], gain[0])
        with self.assertRaises(ValueError):
            angular_continuation(d, 15, z)
        with self.assertRaises(ValueError):
            angular_continuation(d, 4, 0)
        with self.assertRaises(ValueError):
            ellipse(K, 1, 1, 0.1, [0.0, 0.0], P, circle(12))
