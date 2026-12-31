import unittest
from fractions import Fraction as F

from inverse_physics.certified import pair_interval, separation_lab
from inverse_physics.continuous import Region, enclose, invert, precondition, report
from inverse_physics.spread import recover_pair, spread, sqrt_band


class TestIntervals(unittest.TestCase):
    def test_certified_probe(self):
        lab, claims = separation_lab()
        self.assertEqual(lab.adaptive().tests, ("mixed",))
        for label, s in claims.items():
            if label == "mixed":
                self.assertGreater(s["gap_lo"], s["twice_noise"])
            else:
                self.assertLess(s["gap_hi"], s["twice_noise"])

    def test_close_box(self):
        r = Region("two", (".45", ".55"), (".019", ".021"))
        pred = enclose({1: 1}, ".01", r, order=3)
        v, err, _ = pair_interval({1: 1}, ".01", ".02", ".5", order=4, rho=2)
        self.assertLessEqual(abs(v - pred.center) + err, pred.radius)
        kept, s = invert([r], ".01", [({1: 1}, v, err)], resolution="1e-9", max_boxes=0)
        self.assertEqual(kept, [r])
        self.assertEqual(s["unprocessed"], 1)

    def test_exhausted(self):
        r = Region("two", (".2", ".8"), (".033", ".048"))
        result, stat = invert(
            [r], ".005", [({1: 1}, ".000050097", "1e-9")], max_boxes=1, resolution="1e-15", order=3
        )
        self.assertEqual(stat["unprocessed"], 2)
        self.assertEqual(len(result), 2)
        for h in r.h:
            self.assertTrue(
                any(x.p[0] <= F(1, 2) <= x.p[1] and x.h[0] <= h <= x.h[1] for x in result)
            )
        self.assertEqual(set(report(result)), {"two"})

    def test_subdivision_monotonicity(self):
        r = Region("two", (".45", ".55"), (".033", ".048"))
        data = [({1: 1}, F(".000050097"), F("1e-9")), ({2: 1}, F(".0000000809"), F("1e-9"))]
        cut = precondition(r, ".005", data)
        self.assertLess(cut.p[1] - cut.p[0], F(1, 100))
        self.assertTrue(cut.h[0] <= F(".04") <= cut.h[1])
        self.assertTrue(cut.p[0] <= F(".5") <= cut.p[1])

    def test_spread(self):
        readings = [F(n, 10**9) for n in (50097, 49901, 80, 49999, 25089, 24991)]
        q = recover_pair(
            readings,
            F(1, 10**9),
            radius=".005",
            separation=(".033", ".048"),
            p_limits=(".45", ".55"),
            rival_radius=".0075",
        )
        self.assertFalse(q["single_not_excluded"])
        self.assertTrue(q["pair_not_excluded"])
        l, u = q["half_separation"]
        self.assertLess(l, F(1, 25))
        self.assertGreater(u, F(1, 25))
        self.assertLess(u - l, F(1, 1000))
        with self.assertRaisesRegex(ValueError, "inconclusive"):
            spread(readings, 1)
        l, u = sqrt_band(F(2), F(3))
        self.assertTrue(l * l <= 2 and u * u >= 3)
