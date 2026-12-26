"""Replay multiple-period bounds in the original units and axes."""
import unittest
from dataclasses import replace

from audit_turns import check
from classify import classify
from cyclic import verify_grids
from effective import decide
from multiples import Plan, bounds, verify
from test_cyclic import can_place


def instance(a, d, s, t, periods, k=1):
    b = d*a+1
    q, r = k*a+s, periods*a+t
    return (q*b, r*b, a, b), q*r*b//a


class MultipleTests(unittest.TestCase):
    def direct(self, args, optimum, kind):
        upper, plan = bounds(*args)
        self.assertEqual((upper, plan.count, plan.mode), (optimum, optimum, kind))
        self.assertTrue(verify(*args, 1, plan))
        self.assertTrue(verify(*args, optimum, plan))
        self.assertFalse(verify(*args, optimum+1, plan))
        check(*args, optimum, [plan.tile_at(i) for i in range(optimum)])
        self.assertTrue(decide(*args, optimum))
        self.assertFalse(decide(*args, optimum+1))
        yes = classify(*args, optimum)
        self.assertEqual(yes.result, "YES", args)
        if type(yes.witness) is Plan:
            self.assertTrue(verify(*args, optimum, yes.witness))
        self.assertEqual(classify(*args, optimum+1).result, "NO", args)

    def test_paper(self):
        for A, B, a, b, n, mode in (
                (221, 493, 8, 17, 800, "period"),
                (221, 629, 8, 17, 1022, "backward"),
                (325, 725, 8, 25, 1178, "stair"),
                (80, 152, 7, 8, 217, "backward"),
                (459, 1323, 13, 27, 1730, "backward")):
            self.direct((A, B, a, b), n, mode)
            self.direct((7*B+4, 7*A+2, 7*b, 7*a), n, mode)

    def test_three_moves(self):
        for g in (2, 3, 4, 29, 2**192-5):
            a = 3*g+2
            for d in (2, 3, 17):
                for periods in (2, 3, 4):
                    args, N = instance(a, d, 2*g+1, a-3, periods)
                    optimum = N-int(periods < 3+(d == 2))
                    high, p = bounds(*args)
                    self.assertEqual((high, p.count), (optimum, optimum))
                    self.samples(args, optimum)
                    if g == 3 and d == periods == 3:
                        self.direct(args, optimum, "three")

    def samples(self, args, n):
        high, plan = bounds(*args)
        self.assertEqual(high, n)
        self.assertTrue(verify(*args, n, plan))
        self.assertFalse(verify(*args, n+1, plan))
        for i in (0, 1, n//4, n//2, 2*n//3, n-2, n-1):
            self.assertTrue(verify_grids(*args, 1, [plan.tile_at(i)]))

    def test_large(self):
        for bits in (47, 256, 1024):
            u = 2**bits+3
            a = u*(u+1)+1
            args, N = instance(a, u-1, u+1, a-u, u)
            self.samples(args, N)
            self.assertEqual(bounds(*args)[1].mode, "backward")
            args, N = instance(a, u-1, u+1, a-u, u-1)
            self.samples(args, N-1)
            args, N = instance(a, u, u+1, a-u, u, k=u+1)
            self.samples(args, N)
            self.assertEqual(bounds(*args)[1].mode, "stair")

    def test_returns(self):
        # Includes a hit exactly at capacity and a shortened last return.
        for a, d, s, t, k, l in ((8, 3, 5, 5, 2, 2), (10, 2, 6, 7, 2, 3),
                                 (13, 3, 8, 10, 3, 3), (17, 2, 7, 10, 2, 3)):
            args, N = instance(a, d, s, t, l, k)
            self.direct(args, N, "stair")
            A, B, u, v = args
            self.direct((5*B+2, 5*A+4, 5*v, 5*u), N, "stair")

    def test_squares(self):
        for h in (2, 3, 2**92+5, 2**384-1):
            for loss in (0, 1):
                m = h*(h-1)+1+loss
                a, s = 4*(m+1), 2*m+1
                args, N = instance(a, m, s, s, h, h)
                self.samples(args, N-loss)
                if h == 2:
                    self.direct(args, N-loss, "period" if loss else "stair")
                if not loss:
                    plan = bounds(*args)[1]
                    b = m*a+1
                    first = (h*b+s*m)*(s+1)
                    last = first+(h-1)*((h*a+s)*b+h-1)-1
                    for i in (first-1, first, first+1, last, last+1):
                        self.assertTrue(verify_grids(*args, 1, [plan.tile_at(i)]))

    def test_edges(self):
        args, N = instance(8, 2, 5, 5, 6, k=4)
        self.direct(args, N, "backward")
        for args in ((21, 22, 2, 4), (5, 7, 2, 3), (15, 15, 3, 5),
                     (19, 40, 3, 4), (20, 41, 3, 4)):
            self.assertEqual(bounds(*args), (None, None))
        args, N = instance(8, 2, 5, 5, 4)
        p = bounds(*args)[1]
        for bad in (None, False, replace(p, a=p.a+1), replace(p, d=True),
                    replace(p, transpose=0), replace(p, periods=2.0),
                    replace(p, mode="three"), replace(p, mode="unused")):
            self.assertFalse(verify(*args, N, bad))
        for i in (-1, N, True, 3.0):
            with self.assertRaises(IndexError):
                p.tile_at(i)
        with self.assertRaises(ValueError):
            bounds(*args[:3], 0)

    def test_cells(self):
        for a, b in ((2, 3), (2, 5), (3, 4)):
            for Q in range(a, 13//b+1):
                for R in range(a, Q+1):
                    args = Q*b, R*b, a, b
                    upper, p = bounds(*args)
                    self.assertTrue(can_place(*args, p.count))
                    self.assertFalse(can_place(*args, upper+1))
                    self.assertTrue(verify(*args, p.count, p))


if __name__ == "__main__":
    unittest.main()
