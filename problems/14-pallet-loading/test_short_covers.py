"""Regression tests on the five binary fields, including direct tile queries."""

import unittest
from dataclasses import replace

import short_covers as sc


class Tests(unittest.TestCase):
    def test_exact_width(self):
        raw = (84509, 4910, 161, 169, 15250)
        ans = sc.decide(*raw)
        self.assertTrue(ans.fits)
        self.assertTrue(sc.verify(*raw, ans.witness))
        self.assertEqual(ans.witness.d, 9)
        self.assertEqual(ans.witness.t, 25)
        self.assertEqual(ans.witness.tile(0), (0, 0, 161, 169))
        self.assertEqual(ans.witness.tile(15249), (84348, 4741, 161, 169))
        for idx in (-1, 15250, False, 1.0):
            with self.assertRaises(IndexError):
                ans.witness.tile(idx)
        earlier = (84508, *raw[1:])
        self.assertFalse(sc.decide(*earlier).fits)
        self.assertFalse(sc.verify(*earlier, ans.witness))

    def test_original_units(self):
        raw = (4914, 84509, 169, 161, 15250)
        reply = sc.decide(*raw)
        self.assertTrue(reply.fits)
        self.assertTrue(reply.witness.transpose)
        self.assertEqual(reply.witness.tile(0), (0, 0, 169, 161))
        self.assertTrue(sc.verify(*raw, reply.witness))
        self.assertFalse(sc.verify(*raw, replace(reply.witness, transpose=False)))
        for z in (None, (), 1, object.__new__(sc.Plan)):
            self.assertFalse(sc.verify(*raw, z))
        for k in (2, 19, 1 << 127):
            scaled = (84509 * k + k - 1, 4910 * k + 3 * k, 161 * k, 169 * k, 15250)
            self.assertTrue(sc.decide(*scaled).fits)
            self.assertFalse(sc.decide(84509 * k - 1, *scaled[1:]).fits)
            self.assertTrue(sc.verify(*scaled, sc.decide(*scaled).witness))

    def test_noncanonical(self):
        for data in ((0, 2, 3, 4, 5), (1, False, 1, 1, 2), (1.0, 1, 2, 3, 4)):
            with self.assertRaises(ValueError):
                sc.decide(*data)
        self.assertIsNone(sc.decide(10, 10, 2, 2, 18))
        self.assertIsNone(sc.decide(32192271, 287742, 3403, 3466, 785352))
        with self.assertRaises(ValueError):
            sc.Plan(3, 8, 6, 172, 3403, 3466, 55, 54)
        plan = sc.Plan(3, 2, 4, 25, 11, 12, 12, 10)
        self.assertTrue(
            sc.verify(plan.width, plan.height, 11, 12, plan.count - 3, plan)
        )
        self.assertFalse(
            sc.verify(plan.width, plan.height, 11, 12, plan.count + 1, plan)
        )
        with self.assertRaises(ValueError):
            replace(plan, t=True)
        with self.assertRaises(ValueError):
            replace(plan, transpose=0)

    def test_divisor_boundary(self):
        self.assertEqual(sc.budget(3, 1, 2, 36), 13)
        self.assertEqual(sc.budget(3, 1, 1, 30), 11)
        # B-KJ=3 divides J=6. A one-row extension gets truncated at allocation.
        self.assertEqual(sc.budget(3, 7, 6, 38), 14)
        with self.assertRaises(ValueError):
            sc.budget(3, 8, 7, 38)

    def test_small_budgets(self):
        for K in range(3, 16):
            h = 3
            J = 4
            for d in range(1, 2 * K):
                B = (K - 1) * h + 1 + J
                t = d * (K - 1) * ((K + 1) * B - J) // (K * B - J)
                self.assertEqual(sc.budget(K, h, J, t), d)
                self.assertEqual(sc.budget(K, h, J, t + 1), d + 1)
                f = (K - 1) * (K * h + J + 1) - h
                a = f + 1
                plan = sc.Plan(K, h, J, t, a, a + 1, f + 1, f)
                for ix in {0, plan.count // 2, plan.count - 1}:
                    x, y, w, r = plan.tile(ix)
                    self.assertTrue(0 <= x < x + w <= plan.width)
                    self.assertTrue(0 <= y < y + r <= plan.height)

    def test_floor_sums(self):
        for n in range(0, 23, 3):
            for a in range(8):
                for b in range(14):
                    for m in range(1, 11):
                        self.assertEqual(
                            sc._sum_floor(n, a, b, m),
                            sum((a * i + b) // m for i in range(n)),
                        )


if __name__ == "__main__":
    unittest.main()
