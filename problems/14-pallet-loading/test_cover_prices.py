"""Test the two cover prices on the original inputs and both exit families."""

import unittest
from collections import Counter

import cover_bounds

import cover_prices
from audit_cover_prices import CASES, dynamic, family


class TestCoverPrices(unittest.TestCase):
    def test_bad_fields(self):
        for bad in (True, 0, -1, 0.5):
            self.assertRaises(ValueError, cover_prices.decide, 1, 2, 3, bad, 5)
            self.assertRaises(ValueError, cover_prices.budget, 7, 10, bad)
            self.assertRaises(ValueError, cover_prices.terminal, bad, 9)
        self.assertRaises(ValueError, cover_prices.terminal, 7, 6)
        self.assertIsNone(cover_prices.decide(10, 10, 2, 2, 25))

    def test_examples(self):
        for f, s, t, a, b, H, n, W in CASES:
            self.assertIsNone(cover_bounds.decide(W - 1, H, a, b, n))
            no = cover_prices.decide(W - 1, H, a, b, n)
            self.assertFalse(no.fits)
            self.assertEqual(no.upper, n - 1)
            yes = cover_prices.decide(W, H, a, b, n)
            self.assertTrue(yes.fits)
            self.assertTrue(cover_bounds.verify(W, H, a, b, n, yes.witness))
            self.assertEqual(yes.witness.upper_cost, cover_prices.budget(f, s, t))

    def test_marks(self):
        stats = Counter()
        for k in [3, 4]:
            q, r, c = k, 1, 0
            for d in range(3):
                f = q + r
                s = (k - 1) * (f - 1) - r - c
                self.assertEqual(cover_prices.terminal(f, s), (d, k, r + c, q, r, c))
                dynamic(f, s, stats)
                q, r, c = q * k - r, q, r
        self.assertEqual(stats["max depth dynamic"], 2)

    def test_depth(self):
        for k in [3, 4, 8]:
            for depth in range(1, 9):
                for mode in range(2):
                    p = family(k, depth, mode)
                    z = cover_prices.terminal(p.f, p.s)
                    self.assertEqual(z.depth, depth)
                    rates = z.limits(p.f, p.t)
                    self.assertLess(rates[mode], rates[1 - mode])
                    self.assertEqual(p.t - rates[mode], p.upper_cost)

    def test_slack_and_rescaling(self):
        p = family(3, 1, 0)
        A, B, a, b, n = p.upper, p.height, p.a, p.b, p.count
        s = min(b - a, a - p.s * (b - a))
        self.assertGreater(s, 1)
        est = cover_prices.Estimate(p, A, A)
        self.assertIn(est, cover_prices.thresholds(A, B + s - 1, b, a, n))
        self.assertNotIn(est, cover_prices.thresholds(A, B + s, a, b, n))
        for scale in [3, 2**134 + 5]:
            w, h = scale * A, scale * (B + s) - 1
            self.assertFalse(
                cover_prices.decide(h, w - 1, scale * a, scale * b, n).fits
            )
            yes = cover_prices.decide(h, w, scale * a, scale * b, n)
            self.assertTrue(yes.witness.transpose)

    def test_next_price(self):
        # A stronger lower budget may cross the first price increase.
        # At that endpoint the strict exclusion no longer follows here.
        p = cover_bounds.Plan(10, 15, 65, 16, 15, 601, 641)
        self.assertEqual(p.lower_cost, 41)
        self.assertEqual(cover_prices.budget(p.f, p.s, p.t), 42)
        self.assertIsNone(cover_prices.decide(p.lower, p.height, p.a, p.b, p.count))
        self.assertFalse(
            cover_prices.decide(p.lower - 1, p.height, p.a, p.b, p.count).fits
        )
        self.assertTrue(cover_prices.decide(p.upper, p.height, p.a, p.b, p.count).fits)

    def test_other_signs(self):
        for p in (
            cover_bounds.Plan(5, 8, 17, 10, 9, 62, 69),
            cover_bounds.Plan(3, 5, 11, 9, 8, 8, 9),
        ):
            a = (p.height, p.a, p.b, p.count)
            self.assertEqual(
                cover_prices.decide(p.upper, *a), cover_bounds.decide(p.upper, *a)
            )
            self.assertFalse(cover_prices.decide(p.upper - 1, *a).fits)


if __name__ == "__main__":
    unittest.main()
