"""Critical height tests on original inputs and direct tile lookups."""
from dataclasses import replace
import unittest
from unittest.mock import patch

from audit_multiples import marker
from classify import classify
from cyclic import verify_grids
from effective import decide
from multiples import Plan, _Five, _Seven, _Wave, bounds, verify
from test_multiples import instance


class CrossingTests(unittest.TestCase):
    def exact(self, args, n):
        high, plan = bounds(*args)
        self.assertEqual((high, plan.count), (n, n))
        self.assertTrue(verify(*args, n, plan))
        self.assertTrue(verify(*args, 1, plan))
        self.assertFalse(verify(*args, n+1, plan))
        for i in (0, n//3, n//2, n-1):
            self.assertTrue(verify_grids(*args, 1, [plan.tile_at(i)]))
        return plan

    def test_table(self):
        for A, B, a, b, n in (
                (7592, 24674, 29, 146, 44243),
                (10431, 34029, 34, 171, 61052),
                (13720, 44884, 39, 196, 80561),
                (17459, 57239, 44, 221, 102769),
                (15450, 57886, 41, 206, 105889),
                (20296, 76228, 47, 236, 139480),
                (12915, 54325, 34, 205, 100661),
                (18772, 79287, 41, 247, 146971),
                (25721, 108953, 48, 289, 202016)):
            for args in ((A, B, a, b), (11*B+7, 11*A+1, 11*b, 11*a)):
                p = self.exact(args, n)
                self.assertEqual(classify(*args, n).result, "YES")
                self.assertEqual(classify(*args, n+1).result, "NO")
                self.assertTrue(decide(*args, n))
                self.assertFalse(decide(*args, n+1))
                if p.mode in ("five", "seven"):
                    self.assertEqual(p.transpose, args[0] > args[1])

    def test_entrance(self):
        for a, s, n, early, lift in ((34, 27, 61052, 20, 29), (39, 31, 80561, 15, 73)):
            v = _Five(a, 5, s, a-5)
            self.assertEqual(v.count, n)
            self.assertEqual(v.terminal(0), lift)
            self.assertEqual(marker(v, 0), v.widths[0]+2)
            self.assertIn(("E", early), v.state(0)[0])
            self.assertEqual(v.state(v.last)[2], (lift, a-5))
            self.assertEqual(sum(marker(v, i) for i in range(v.last+1)), v.b)
            self.assertEqual(v.read(n-1).y+a, v.height)

    def test_rejoin(self):
        for g in range(2, 6):
            a = 7*g+6
            v = _Seven(a, 6, 6*g+5, a-7)
            self.assertEqual(sum(marker(v, i) for i in range(v.last+1)), v.b)
            for j in (3, 5):
                i = j*(a-1)
                shifts = v.state(i)[2]
                self.assertEqual(shifts[1], shifts[3]+1)
                shifts = v.state(i+j+shifts[3]+1)[2]
                self.assertEqual(shifts[1], shifts[3])

    def test_huge_families(self):
        d = 2**1024+37
        for u, a, s in ((5, 34, 27), (5, 39, 31), (7, 20, 17), (7, 27, 23),
                        (7, 34, 29), (7, 41, 35)):
            args, n = instance(a, d, s, a-u, u)
            p = self.exact(args, n)
            cls = _Five if u == 5 else _Seven
            self.assertEqual(p.mode, "five" if u == 5 else "seven")
            with patch.object(cls, "state", side_effect=AssertionError), \
                    patch.object(Plan, "tile_at", side_effect=AssertionError):
                self.assertTrue(verify(*args, n, p))
                for bad in (replace(p, a=a+1), replace(p, d=d-1), replace(p, transpose=0),
                            replace(p, mode="carry"), replace(p, periods=u+1)):
                    self.assertFalse(verify(*args, n, bad))

    def test_linear_threshold(self):
        for h in (2, 3, 4, 5, 6, 21, 2**256+5):
            u = 2*h+1
            for d, g in ((u-1, 3*h+1), (u, 10*h)):
                a = (g+1)*u-1
                for l in (u-1, u, u+1):
                    args, n = instance(a, d, a-g-1, a-u, l)
                    high, p = bounds(*args)
                    self.assertEqual(high, n-int(l <= u))
                    with patch.object(_Wave, "state", side_effect=AssertionError), \
                            patch.object(Plan, "tile_at", side_effect=AssertionError):
                        self.assertTrue(verify(*args, high, p))
                    self.exact(args, high)

    def test_inconclusive(self):
        args, n = instance(44, 6, 35, 39, 5)
        high, p = bounds(*args)
        self.assertEqual((high, p.count), (n, n-1))
        self.assertFalse(verify(*args, n, p))
        self.assertTrue(verify(*args, n-1, p))


if __name__ == "__main__":
    unittest.main()
