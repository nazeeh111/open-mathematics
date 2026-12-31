import unittest

import numpy as np

from benchmarks.cut import Cut, compare


class TestCut(unittest.TestCase):
    def test_geometric_jacobian(self):
        lab = Cut(64, 12)
        c = np.linspace(-0.00012, 0.0001, lab.q)
        w = np.cos(np.arange(lab.q) + 0.2)
        h = 0.0005
        y, report, d = lab.solve(h, c)
        delta = 1.0e-6
        numeric = (
            lab.solve(h, c + w * delta, False)[0] - lab.solve(h, c - w * delta, False)[0]
        ) / (2 * delta)
        np.testing.assert_allclose(d @ w, numeric, rtol=0.00006, atol=2.0e-7)
        self.assertEqual(np.linalg.matrix_rank(d), lab.nout)
        self.assertGreater(report["wall_min_turn"], 0.0)
        self.assertLess(report["algebraic_residual"], 1.0e-9)

    def test_split(self):
        a = compare(64, 14, gap=0.0001)
        self.assertLess(a["first_error"], 1.0e-10)
        self.assertLess(a["moment_error"], 1.0e-10)
        self.assertGreater(a["alternate_gap"], 1.0e-4)
        self.assertGreater(a["split"]["wall_min_turn"], 0.0)
        self.assertAlmostEqual(a["topology"]["minimum_halfplane_distance"], 0.00005, places=11)
        self.assertAlmostEqual(sum(a["alternate_unit_drive"]), 0.0, places=10)
        self.assertAlmostEqual(np.linalg.norm(a["alternate_unit_drive"]), 1.0, places=10)
