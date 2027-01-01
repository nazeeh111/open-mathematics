"""Independent tests for the clustered rational-map experiments."""

import unittest
from math import comb, factorial

import numpy as np

from inverse_physics.layers import far_field
from inverse_physics.maps import wall as laurent
from inverse_physics.poles import (
    disk_response,
    pair,
    series,
    velocity_coefficients,
    wall,
)


class TestNearCircle(unittest.TestCase):
    def test_partial_fractions(self):
        for m in range(1, 5):
            delta = 0.47 / m
            left, right = pair(m, 2 * m + 0.5, delta)
            gap = series(left, 2 * m) - series(right, 2 * m)
            self.assertLess(max(abs(gap[:-1])), 2.0e-15 * delta ** (2 * m + 1.5))
            self.assertAlmostEqual(gap[-1] / delta ** (4 * m + 0.5), 1.0, places=10)
            for a in (left, right):
                self.assertGreater(min(a[:, 1]), 0.0)

    def test_rightmost_and_derivatives(self):
        left, right = pair(2, 4.5, 0.18, weight=7.0)
        delta = 7.0 * 0.18**4.5 / factorial(4)
        a, b = [wall(1, p, 240) for p in (left, right)]
        self.assertAlmostEqual(max(abs(a[0] - b[0])), delta, places=13)
        self.assertAlmostEqual(max(a[0].real) - max(b[0].real), delta, places=13)
        n = 128
        for k, x in enumerate(wall(1, left, n, cluster=0.34, offset=0.13)):
            # Differentiation in uniform angular coordinates by FFT.
            z = wall(1, left, n, cluster=0.34, offset=0.13)[0]
            f = np.fft.fft(z)
            exact = np.fft.ifft(f * (1j * np.fft.fftfreq(n, 1 / n)) ** k)
            np.testing.assert_allclose(x, exact, atol=5e-11, rtol=0.0)

    def test_disk_limit(self):
        for m in (1, 2, 4):
            got = velocity_coefficients([1] * (2 * m), 30)
            ref = [comb(j - 1, 2 * m - 1) for j in range(1, 31)]
            np.testing.assert_array_equal(got, ref)

    def test_angular_prediction(self):
        # Central differences in the independent integral solver on different
        # grids. The disk method has no boundary panels.
        k, a, inc = 1.63, 1.15, 0.57
        rc = np.arange(21) * 2 * np.pi / 21
        h = 1.0e-5

        def run(d):
            v = [0, 0, a, 0, 0, d, 0]
            return far_field(k, inc, rc, [laurent(v, 92)])[0]

        diff = (run(h) - run(-h)) / (2 * h)
        np.testing.assert_allclose(disk_response(k, a, inc, rc, [0, 0]), diff, rtol=0, atol=2.0e-8)
        u = disk_response(k, a, inc, rc, [1, 1, 1, 1])
        v = disk_response(k, a, inc, rc, [1, 1, 1, 1], modes=38)
        np.testing.assert_allclose(u, v, rtol=0, atol=1.0e-12)

    def test_invalid(self):
        for m, s, w in ((0, 3, 0.1), (2, 3, 0.1), (1, 3, 0.5), (2, 5, -0.1)):
            with self.assertRaises(ValueError):
                pair(m, s, w)
        with self.assertRaises(ValueError):
            wall(1, [[1.0, 0.02]], 10)
        with self.assertRaises(ValueError):
            wall(1, [[0.99, 0.02]], 10)
        with self.assertRaises(ValueError):
            disk_response(2, 1, 0, [1.0], [1.01])
        with self.assertRaises(ValueError):
            series([[0.1, 0.02]], 0)


if __name__ == "__main__":
    unittest.main()
