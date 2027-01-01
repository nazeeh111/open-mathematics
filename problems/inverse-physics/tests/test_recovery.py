"""Contradiction tests and independent forward calculations for the new experiments."""

import json
from pathlib import Path
from unittest import TestCase

import numpy as np

from benchmarks.crossed import ALPHA, mode
from benchmarks.paths import score
from inverse_physics.crossed import SwitchedTank
from inverse_physics.layers import far_field, radial_wall
from inverse_physics.paths import buffered_estimate, continue_inward, trace_and_fill
from inverse_physics.waves import ball, circle, collocation


class Layers(TestCase):
    def test_disk_resonance(self):
        t = np.arange(66) * 2 * np.pi / 66
        k = 4.3
        c = 0.2 - 0.15j
        for size in (1.0, 2.40482555769577 / k, 1.81):
            val, r = far_field(k, 0.69, t, [radial_wall(96, size, center=c)])
            ref = ball(k, size, [np.cos(0.69), np.sin(0.69)], circle(66), [c.real, c.imag])[0]
            self.assertLess(r, 1e-11)
            np.testing.assert_allclose(val, ref, atol=1e-11, rtol=1e-10)

    def test_two_components(self):
        def pair(n, r):
            return np.concatenate([np.array([s * 0.72, 0]) + r * circle(n) for s in (-1, 1)])

        m = 80
        angles = np.arange(m) * np.pi * 2 / m
        a, _ = far_field(
            4.3, 0.0, angles, [radial_wall(96, 0.43, center=s * 0.72) for s in (-1, 1)]
        )
        b, d = collocation(4.3, [1, 0], circle(m), pair(200, 0.43), pair(86, 0.3))
        self.assertEqual(d["sources"], 172)
        self.assertLess(np.max(abs(a - b)), 1e-9)

    def test_invalid_geometry(self):
        with self.assertRaises(ValueError):
            radial_wall(65, 1)
        with self.assertRaises(ValueError):
            radial_wall(64, 1, [0], [1.5])
        with self.assertRaises(ValueError):
            far_field(4.0, 0.0, [1.0], [radial_wall(64, 1)] * 2)


class Front(TestCase):
    def test_vacuum(self):
        r, t, x = continue_inward(4.0, 0.23, np.zeros(80, dtype=complex), angles=48, radii=35)
        np.testing.assert_allclose(
            x, np.exp(4j * r[:, None] * np.cos(t[None, :] - 0.23)), atol=1e-14
        )
        free, masked = trace_and_fill(np.ones((51, 51)))
        self.assertTrue(free.all())
        self.assertFalse(masked.any())

    def test_barrier(self):
        z = np.ones((61, 61))
        z[10:51, [10, 50]] = 0.0
        z[[10, 50], 10:51] = 0.0
        reach, inside = trace_and_fill(z, extent=1.5)
        self.assertFalse(reach[30, 30])
        self.assertTrue(inside[30, 30])
        z[10, 30] = 1.0
        reach, inside = trace_and_fill(z, extent=1.5)
        self.assertTrue(reach[30, 30])
        self.assertFalse(inside[30, 30])
        with self.assertRaises(ValueError):
            trace_and_fill(np.zeros_like(z))
        with self.assertRaises(ValueError):
            continue_inward(4.0, 0.0, np.ones(50), steps=[(1.3, 8), (1.4, 6)])

    def test_unseen_replay(self):
        data = Path(__file__).resolve().parents[1] / "benchmarks"
        p = json.loads((data / "buffered_protocol.json").read_text())
        row = json.loads((data / "buffered.json").read_text())["cases"][0]
        noise = np.random.default_rng(p["seeds"]["errors"])
        f = np.asarray(row["clean_readings"]) @ [1.0, 1j]
        x = np.linspace(-1.52, 1.52, 281)
        hit = x[None, :] - 1j * x[:, None] - complex(*row["center"])
        radii = 1 + sum(
            a * np.cos(l * np.angle(hit) + b)
            for l, (a, b) in enumerate(zip(p["harmonics"], row["phases"], strict=True), 2)
        )
        truth = abs(hit) <= radii
        for rule, expected in zip(p["rule"], row["tests"], strict=True):
            y = f + np.exp(2j * np.pi * noise.random(len(f))) * rule["error"]
            reached, estimate, buf = buffered_estimate(
                p["k"], p["angle"], y, cutoff=rule["cutoff"], threshold=rule["threshold"]
            )
            self.assertTrue(np.isfinite(buf).all())
            observed = score(truth, reached, estimate)
            self.assertAlmostEqual(observed["overlap"], expected["revised"]["overlap"], delta=2e-4)


class ElectrodePair(TestCase):
    def test_grid(self):
        t = SwitchedTank(32, 3, 5)
        np.testing.assert_allclose(t.gradient.sum(axis=1), 0.0, atol=1e-10)
        np.testing.assert_allclose(
            np.einsum("ij,ijk->ik", t.z[t.tri], t.gradient),
            np.tile([1, 1j], (len(t.tri), 1)),
            atol=1e-12,
        )
        self.assertAlmostEqual(t.pair(1, 0), t.pair(1, 1), places=9)
        self.assertAlmostEqual(t.pair(np.eye(2), 0), t.pair(1, 0), places=10)
        with self.assertRaises(ValueError):
            t.bulk([[1, 2], [0, 1]])
        with self.assertRaises(ValueError):
            t.compare(2, 1)
        with self.assertRaises(ValueError):
            t.pair(1, 0, 0)
        with self.assertRaises(ValueError):
            t.pair(1, 2)

    def test_blind_direction(self):
        t = SwitchedTank(32, 4, 6)
        _, g, _ = t.pair(1, 0, packed=True)
        v = g[:, ::-1] * [1, -1]
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        b = np.eye(2) + 0.4 * (abs(t.center) < 0.6)[:, None, None] * v[:, :, None] * v[:, None, :]
        stat = t.compare(1.0, b)
        self.assertLess(abs(stat["powers"][0]["change"]), 1e-10)
        self.assertGreater(stat["powers"][1]["change"], 1e-2)
        self.assertGreater(stat["ideal_subspace"], 1e-2)

    def test_interface(self):
        tank = SwitchedTank(64, 7, 6)
        a = np.where(np.cos(2 * np.angle(tank.center)) > 0, 2.0, 0.5)
        s = 0.25
        b = np.where(abs(tank.center) < s, 1.5 * a, a)
        for i, nu in enumerate((ALPHA, 2 - ALPHA)):
            f = mode(tank.edge_angles, i)
            old = tank.neumann(a, f)[0][0, 0]
            new = tank.neumann(b, f)[0][0, 0]
            exact = 0.4 * s ** (2 * nu) / (1 + 0.2 * s ** (2 * nu))
            self.assertLess(abs((1 - new / old) / exact - 1), 0.01)
