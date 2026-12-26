"""Boundary cases for the rank test and the first two supplies."""
from dataclasses import replace
import unittest
from unittest.mock import patch

from audit_turns import check
from classify import classify
from cyclic import verify_grids
from effective import decide
from multiples import Plan, bounds, verify, _Carry, _Wave, _rank_excludes
from test_multiples import instance


class RankTests(unittest.TestCase):
    def exact(self, args, n):
        hi, plan = bounds(*args)
        self.assertEqual((hi, plan.count), (n, n))
        self.assertTrue(verify(*args, n, plan))
        self.assertFalse(verify(*args, n+1, plan))
        self.assertTrue(verify(*args, 1, plan))
        for i in (0, n//5, n//2, n-1):
            self.assertTrue(verify_grids(*args, 1, [plan.tile_at(i)]))
        return plan

    def test_four(self):
        for g in (2, 3, 4, 7, 2**137, 2**1024+1):
            for d in (3, 5, 2**173-1):
                a = 4*g+3
                args, N = instance(a, d, 3*g+2, a-4, 4)
                self.exact(args, N)
                args, N = instance(a, d, 3*g+2, a-4, 3)
                self.exact(args, N-1)

    def test_five(self):
        for g in (2, 3, 4, 5, 6, 7, 8, 2**271):
            a = 5*g+4
            for l in (4, 5, 6):
                args, N = instance(a, 4, 4*g+3, a-5, l)
                n = N-int(l < 5 or l == 5 and g >= 6)
                self.exact(args, n)
                A, B, u, v = args
                self.exact((9*B+3, 9*A+7, 9*v, 9*u), n)
        self.assertTrue(_rank_excludes(34, 27, 29, 23))
        self.assertFalse(_rank_excludes(29, 23, 24, 19))

    def test_odd(self):
        for h in (2, 3, 5, 18, 2**129, 2**512-1):
            u = 2*h+1
            g = h*(u-2)+1
            a = (g+1)*u-1
            for l in (u-1, u, u+1):
                args, N = instance(a, u-1, a-g-1, a-u, l)
                with patch.object(_Wave, "state", side_effect=AssertionError), \
                     patch.object(Plan, "tile_at", side_effect=AssertionError):
                    hi, p = bounds(*args)
                    self.assertEqual(hi, N-int(l <= u))
                    self.assertTrue(verify(*args, hi, p))
                self.exact(args, hi)

    def test_integrated(self):
        for args, n in (((1196, 3266, 15, 46), 5661), ((1425, 4503, 14, 57), 8041),
                        ((1825, 7519, 18, 73), 10443), ((6084, 19773, 29, 117), 35455),
                        ((8357, 27263, 34, 137), 48912)):
            p = self.exact(args, n)
            for count, expected in ((n, "YES"), (n+1, "NO")):
                self.assertEqual(classify(*args, count).result, expected)
                self.assertIs(decide(*args, count), count == n)
            if n <= 10500:
                check(*args, n, [p.tile_at(i) for i in range(n)])

    def test_rejection(self):
        A, B = 1196, 3266
        args = 7*B+2, 7*A+1, 7*46, 7*15
        p = self.exact(args, 5661)
        self.assertEqual((p.mode, p.transpose), ("carry", True))
        with patch.object(_Carry, "state", side_effect=AssertionError):
            self.assertTrue(verify(*args, 5661, p))
            for bad in (replace(p, transpose=False), replace(p, mode="backward"),
                        replace(p, t=p.t+1), replace(p, k=True), replace(p, d=3.0)):
                self.assertFalse(verify(*args, 5661, bad))
        for i in (-1, 5661, False, 1.0):
            with self.assertRaises(IndexError):
                p.tile_at(i)
        check(*args, 5661, [p.tile_at(i) for i in range(5661)])


if __name__ == "__main__":
    unittest.main()
