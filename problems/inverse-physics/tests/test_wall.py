"""Use independent voltages and closed-form examples for the moving wall."""

import json
import unittest
from pathlib import Path

import numpy as np

from benchmarks import masks, shape
from inverse_physics.wall import recover

ROOT = Path(__file__).resolve().parents[1]


class TestWall(unittest.TestCase):
    def test_circle_and_gauge(self):
        for m in [9, 24, 37]:
            u = -np.sin(np.arange(m) * 2 * np.pi / m) + 42.0
            got = recover(u, samples=64)
            self.assertAlmostEqual(got.area, np.pi, places=11)
            self.assertLess(np.max(np.abs(got.angular_speed - 1)), 1.0e-10)
            self.assertLess(np.max(abs(abs(got.boundary) - 1)), 1.0e-10)
            self.assertLess(got.residual, 1.0e-10)

    def test_independent_trace(self):
        record = json.loads((ROOT / "benchmarks/shape.json").read_text())
        for name, case in record.items():
            for row in case["series"] + case["fem"]:
                with self.subTest(name=name, size=len(row["voltages"])):
                    got = recover(row["voltages"], cutoff=21 if "rings" in row else None)
                    self.assertLess(abs(got.area - row["area"]), 1.0e-9)
                    self.assertLess(got.residual, 1.0e-8)
            self.assertLess(case["fem"][-1]["area_error"], 0.0001)

    def test_live_mapped_triangles(self):
        body = shape.Body(shape.CASES["cove"])
        read, residual, area = shape.triangles(body, 24, 128, seed=1868)
        self.assertLess(residual, 2.0e-10)
        self.assertLess(abs(area - body.area), 0.002)
        rec = recover(read(75), cutoff=17)
        self.assertLess(abs(rec.area - body.area), 0.0016)

    def test_input_rejected(self):
        for v in (
            [1.0, 1.0, 1.0],
            [1.0, np.nan, 1.0, 1.0, 1.0],
            [0, 1j, 0, 1, 7],
            [[1, 2, 3, 4, 5]],
        ):
            with self.assertRaises(ValueError):
                recover(v)
        with self.assertRaises(ValueError):
            recover(np.arange(8.0), cutoff=4)
        with self.assertRaises(ValueError):
            recover(np.arange(8.0), cutoff=2, grid=127)
        with self.assertRaises(ValueError):
            recover(np.array([1.0, 4.0, 0.0, -10.0, 0.0]), limit=1)

    def test_metric_profile(self):
        for n in (0, 8, 16, 129):
            theta = np.arange(4001) * 2 * np.pi / 4001
            speed, z = masks.profile(theta, n)
            beta = 1.01 + (0.2 * np.cos(n * theta) if n else 0.0)
            np.testing.assert_allclose(speed / (z + masks.A), beta - 0.49, atol=1.0e-13)
            if n:
                f = (1 + 0.1 * np.exp(1j * n * theta)) ** 2 * (
                    1 + 0.2 * np.exp(1j * n * theta)
                ) ** 2
                np.testing.assert_allclose(abs(f), speed, atol=1.0e-13)
        self.assertGreater(masks.area(0) - masks.area(16384), 0.32)

    def test_angular_and_physical(self):
        for step, kind in ((0.0, "all"), (0.98, "quarter"), (1.96, "all")):
            prediction = masks.fourier(8, step, kind)
            value, _ = masks.physical(8, step, kind, 16)
            self.assertLess(abs(value - prediction), 0.003)
        with self.assertRaises(ValueError):
            masks.fourier(4096, 0.98, size=8192)
