import hashlib
import json
import unittest
from pathlib import Path

import numpy as np

from inverse_physics import flow, waves


class TestWaves(unittest.TestCase):
    def test_derivative_and_divergence(self):
        k = 4.5
        angle = 0.37
        p = [np.cos(angle), np.sin(angle)]
        directions = waves.circle(128)
        r = 1.31 + 1.0e-5 * np.arange(-1, 2)
        t = 0.78 + 1.0e-5 * np.arange(-1, 2)

        def grid(freq):
            f, df = waves.ball(freq, 1.0, p, directions)
            return flow.field_grid(freq, angle, flow.coefficients(freq, f, df, 14), r, t)

        u, v, wr, wt, f = grid(k)
        np.testing.assert_allclose(v, (grid(k + 1e-5)[0] - grid(k - 1e-5)[0]) / 2.0e-5, atol=2.0e-7)
        div = ((r[-1] * wr[-1, 1] - r[0] * wr[0, 1]) + (wt[1, -1] - wt[1, 0])) / (r[1] * 2.0e-5)
        self.assertAlmostEqual(div, f[1, 1], places=6)

    def test_protocol(self):
        root = Path(__file__).resolve().parents[1] / "benchmarks"
        data = json.loads((root / "flow.json").read_text())
        self.assertEqual(
            hashlib.sha256((root / "wave_protocol.json").read_bytes()).hexdigest(), data["protocol"]
        )
        b = data["withheld"]
        vals = np.array(b["measurements"])
        f = vals[:, 0] + 1j * vals[:, 1]
        df = vals[:, 2] + 1j * vals[:, 3]
        g = data["grid"]
        r = np.linspace(g["inner"], g["outer"], g["radial_count"])
        t = np.arange(g["angular_count"]) * 2 * np.pi / g["angular_count"]
        m = data["selected_order"]
        est, _, edge = flow.radial_scan(b["k"], b["angle"], f, m, r, t)
        self.assertFalse(np.any(edge))
        self.assertLess(np.max(abs(est - b["truth"])), 0.002)
        np.testing.assert_allclose(est, b["experiments"][2]["estimate"], atol=1.0e-7)
        current = flow.Current(b["k"], b["angle"], f, df, m, 0.72, 1.8, nr=96, nt=152)
        pts, rows = current.trace(32, [0.15, 0.3, 0.45], 0.03)
        self.assertEqual(pts.shape, (4, 2, 32))
        self.assertGreater(rows[-1]["swept_area"], rows[0]["swept_area"])
        self.assertGreater(rows[-1]["production"], rows[0]["production"])

    def test_cutoff(self):
        with self.assertRaises(ValueError):
            flow.coefficients(1, [0, 1], [0, 1], 1)
        with self.assertRaises(ValueError):
            flow.radial_scan(1, 0, [0, 0, 0], 1, [1, 1, 2], [0, 1])
        f, df = waves.ball(2.0, 1.0, [1.0, 0.0], waves.circle(80))
        r = np.array([0.98, 0.999, 1.018, 1.02])
        estimate, _, edge = flow.radial_scan(2, 0, f, 9, r, np.linspace(0, 6.2, 11), df)
        self.assertFalse(np.any(edge))
        np.testing.assert_allclose(estimate, 1.0, atol=0.0005)
