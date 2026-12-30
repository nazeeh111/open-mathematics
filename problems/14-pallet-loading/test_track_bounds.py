"""Exercise recognition, verification and every public reader branch."""

import unittest
from collections import Counter
from dataclasses import replace
from math import gcd

from audit_track_bounds import audit_original, board, raw
from track_bounds import Plan, blocks, decide, lower, rates, sharp, thresholds, verify


class TestTrack(unittest.TestCase):
    def test_wrong_parameters(self):
        for data in ((2, 5, 1), (3, 1, 1), (True, 5, 1), (5, 0, 1), (5, 2, 3)):
            self.assertRaises(ValueError, rates, *data)
        for data in ((0, 12, 1, 2, 3), (4, 7, True, 4, 2)):
            self.assertRaises(ValueError, decide, *data)
        self.assertIsNone(decide(32, 14, 2, 2, 17))
        self.assertIsNone(decide(23, 16, 2, 3, 6))

    def test_sharp(self):
        self.assertTrue(sharp(3, 21, 8))
        self.assertTrue(sharp(3, 42, 16))
        self.assertFalse(sharp(3, 11, 4))
        self.assertEqual(lower(3, 30, 8, 172), 64)
        for m in range(1, 41):
            self.assertEqual(lower(3, 30, 8, 172 * m), 63 * m + 1)

    def test_known_gap(self):
        P = board(3, 11, 4, 166, 64)
        self.assertEqual(P.necessary, 63)
        self.assertEqual(min(P.layered, P.rotated), 64)
        self.assertIsNone(P.minimum)
        self.assertIsNone(decide(P.lower, P.height, P.a, P.b, P.count))

    def test_general_dilation(self):
        P = board(3, 8, 3, 13, 9)
        self.assertEqual(raw(P), (25160, 2847, 121, 129, 4589))
        self.assertFalse(P.direct)
        self.assertRaises(ValueError, P.tile, 0)
        audit_original(P, Counter())
        self.assertTrue(decide(*raw(P)).fits)

    def test_slack(self):
        P = board(3, 21, 8, 55, 21)
        slack = min(P.b - P.a, P.a - P.s * (P.b - P.a))
        self.assertIn(P, thresholds(P.upper, P.height + slack - 1, P.a, P.b, P.count))
        self.assertNotIn(P, thresholds(P.upper, P.height + slack, P.a, P.b, P.count))
        for i in (0, 1, P.count // 2, P.count - 1):
            x, y, w, z = P.tile(i)
            Q = replace(P, transpose=True)
            self.assertEqual(Q.tile(i), (y, x, z, w))

    def test_verify(self):
        P = board(3, 3, 1, 8, 3)
        data = raw(P)
        self.assertTrue(verify(*data, P))
        self.assertFalse(verify(*data, replace(P, t=7)))
        self.assertFalse(verify(*data, replace(P, transpose=True)))
        self.assertFalse(verify(*data, object()))
        self.assertTrue(verify(P.upper, P.height, P.a, P.b, 1, P))
        self.assertRaises(ValueError, replace, P, transpose=1)
        for i in (-1, P.count, None, True, 1.5):
            self.assertRaises(IndexError, P.tile, i)

    def test_shadowed_validation(self):
        item = object.__new__(Plan)
        data = (1510, 13, 1, 2, 12056)
        self.assertFalse(verify(*data, item))
        for key, value in dict(k=3, s=3, h=1, t=8, a=1, b=2,
                               p=500, q=1, transpose=False).items():
            object.__setattr__(item, key, value)
        self.assertGreater(data[-1] * data[2] * data[3], data[0] * data[1])
        self.assertFalse(verify(*data, item))
        object.__setattr__(item, "__post_init__", lambda: None)
        self.assertFalse(verify(*data, item))

    def test_unpriced(self):
        P = Plan(3, 3, 1, 8, 15, 17, 20, 17)
        self.assertTrue(verify(*raw(P), P))
        self.assertRaises(ValueError, lambda: P.lower)
        self.assertIsNone(P.minimum)

    def test_nonunit_price(self):
        # Brute-check row maxima independently in a coprime nonunit family.
        seen = 0
        for p, q in ((15, 13), (16, 13), (17, 15), (23, 21)):
            for u in range(1, 40):
                a = (q * u) // (p - q) + 1
                b = a + u
                P = Plan(3, 3, 1, 8, a, b, p, q)
                if P.minimum is None:
                    continue
                assert gcd(p, q) == 1 and p - q > 1
                W = P.lower - 1
                self.assertEqual(
                    max(q * i + p * ((W - a * i) // b) for i in range(W // a + 1)),
                    p * q * 8,
                )
                self.assertIn(P, thresholds(*raw(P)))
                seen += 1
        self.assertGreater(seen, 5)

    def test_multiple_blocks(self):
        for k, s, h, t in ((3, 21, 8, 111), (3, 34, 13, 250), (4, 56, 15, 420)):
            P = board(k, s, h, t, t)
            self.assertTrue(sharp(k, s, h))
            self.assertGreater(sum(rep for rep, d, g in blocks(k, s, h, t)), 1)
            self.assertTrue(verify(*raw(P), P))
            for i in (0, P.count // 2, P.count - 1):
                x, y, w, z = P.tile(i, expand=True)
                self.assertLessEqual(x + w, P.upper)
                self.assertLessEqual(y + z, P.height)


if __name__ == "__main__":
    unittest.main()
