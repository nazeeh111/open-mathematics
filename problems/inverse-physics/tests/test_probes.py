import unittest

import numpy as np

from benchmarks.strip import Graph
from inverse_physics.probe import DiskProbe, amp, diagonal
from inverse_physics.strip import forward, menu, recover
from inverse_physics.waves import ball


class TestStrip(unittest.TestCase):
    def test_singletons(self):
        for a in [1.0e-13, 1.0, 1.0e13]:
            g, j = recover(2, 1, a, [1.0])
            np.testing.assert_array_equal(g, [[1.0, -1.0], [-1.0, 1.0]])
            np.testing.assert_array_equal(j, [1.0, -1.0])

    def test_all_splits(self):
        rng = np.random.default_rng(1271)
        for n in range(2, 10):
            graph = Graph(n, rng)
            truth = graph.ports()
            for split in range(1, n):
                masks = menu(n, split)
                self.assertEqual(len(set(masks)), n * (n - 1) // 2)
                data = graph.powers(split)
                M, j = recover(n, split, graph.a, data)
                np.testing.assert_allclose(M, truth, atol=1.0e-9, rtol=0.0)
                np.testing.assert_allclose(forward(M, split, graph.a), data, atol=1.0e-9, rtol=0.0)
                self.assertAlmostEqual(j[:split].sum(), 1.0, places=9)
                self.assertAlmostEqual(j[split:].sum(), -1.0, places=9)

    def test_failure_paths(self):
        for args in [
            (3, 1, 1, [1, 2]),
            (2, 0, 1, [1]),
            (3, 1, -1, [1, 2, 3]),
            (3, 2, 1, [1, 1, 1]),
            (3, 1, 0.1, [1, 0.8, 1.2]),
        ]:
            with self.assertRaises(ValueError):
                recover(*args)


class TestPoint(unittest.TestCase):
    def test_equations(self):
        k = 3.5
        for z in [-0.46 + 0.06j, 0.46 - 0.06j]:
            probe = DiskProbe(k, 0.42, z)
            value = ball(k, 0.42, [1, 0], [[-1.0, 0.0]], [z.real, z.imag])[0][0]
            self.assertLess(abs(value - probe.baseline()), 1.0e-12)
            x = -1.4 + 0.8j
            f, checks = probe.response(x, 0.15, 7.0, True)
            self.assertLess(max(checks.values()), 1.0e-9)
            self.assertLess(
                abs(f - DiskProbe(k, 0.42, z, order=25).response(x, 0.15, 7.0)), 1.0e-10
            )
            gap = probe.response(x, 0.006, 7.0) - probe.baseline()
            first = -0.25j * amp(k) * 7.0 * np.pi * 0.006**2 * probe.field(x) ** 2
            self.assertLess(abs(gap / first - 1), 0.005)
            with self.assertRaises(ValueError):
                probe.response(z, 0.15, 7.0)

    def test_transfer(self):
        obj = DiskProbe(1.0, 1.25, order=16, radial=True)
        y = 6.8
        self.assertAlmostEqual(diagonal(1.0, 1.25, y, 40), diagonal(1.0, 1.25, y, 65), places=10)
        self.assertAlmostEqual(
            obj.response(y, 0.12, 0.6), obj.response(1j * y, 0.12, 0.6), places=12
        )
