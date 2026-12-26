"""Replay certificates with the original scale, axis order and copy count."""
from dataclasses import replace
from math import gcd
import unittest

from audit_turns import check
from classify import classify
from cyclic import Grid, verify_grids
from effective import decide
from one_change import Plan, bounds, split_grids, verify
from test_cyclic import can_place


def family(j, d):
    t = j+1
    p, q = t*t+1, j*t+1
    s = j*p-t
    a = s+1
    b = d*a+1
    Q, R = p+s, q+t
    target = d*Q*R+Q+t+j*t-1
    return (Q*b+a-p, R*b+a-q, a, b), target-int(d < j)


class CapacityTests(unittest.TestCase):
    def assert_layout(self, args, expected):
        upper, plan = bounds(*args)
        self.assertEqual((plan.count, upper), (expected, expected))
        self.assertTrue(verify(*args, expected, plan))
        self.assertTrue(verify(*args, 1, plan))
        self.assertFalse(verify(*args, expected+1, plan))
        grids = [plan.grid_at(i) for i in range(plan.groups)]
        tiles = [plan.tile_at(i) for i in range(expected)]
        check(*args, expected, grids)
        check(*args, expected, tiles)
        flat = [Grid(g.x+g.w*x, g.y+g.h*y, g.w, g.h, 1, 1) for g in grids
                for y in range(g.rows) for x in range(g.columns)]
        self.assertCountEqual(tiles, flat)
        return plan

    def test_regressions(self):
        cases = [(425,425,12,25,601), (61,139,10,11,75),
                 (111,259,10,21,136), (519,250,13,27,369),
                 (521,201,18,19,304), (1007,381,18,37,575),
                 (78,58,5,11,82), (1101,479,19,39,711),
                 (189,329,11,23,244), (306,703,16,33,406),
                 (852,2374,25,76,1063), (53684,76180,1089,2223,1688),
                 (883,429,17,35,636)]
        kinds = set()
        for W, H, a, b, n in cases:
            for args in ((W,H,a,b), (9*H+7,9*W+2,9*b,9*a)):
                plan = self.assert_layout(args, n)
                kinds.add((bool(plan.stacks), plan.frame, plan.split, bool(plan.cut)))
                self.assertTrue(decide(*args,n))
                self.assertFalse(decide(*args,n+1))
                yes = classify(*args, n)
                self.assertEqual(yes.result, "YES", (args, yes))
                if type(yes.witness) is Plan:
                    self.assertTrue(verify(*args, n, yes.witness))
                self.assertEqual(classify(*args, n+1).result, "NO", args)
        self.assertIn((True,True,False,False), kinds)
        self.assertIn((False,False,True,False), kinds)
        self.assertTrue(any(k[-1] for k in kinds))

    def test_large(self):
        for j in (2, 3, 5, 17, 2**64+5, 2**1024-1):
            for d in (j-1, j):
                args, n = family(j, d)
                upper, plan = bounds(*args)
                self.assertEqual((n, n, d == j), (upper, plan.count, plan.split))
                self.assertTrue(verify(*args, n, plan))
                self.assertFalse(verify(*args, n+1, plan))
                for i in (0, 1, n//4, n//2, 2*n//3, n-2, n-1):
                    self.assertTrue(verify_grids(*args,1,[plan.tile_at(i)]))
                for i in (0, plan.groups//2, plan.groups-1):
                    self.assertTrue(verify_grids(*args,1,[plan.grid_at(i)]))

    def test_exceptional_threshold(self):
        for P, t in ((2,4), (3,6), (4,8), (2**160+1,2**282+2)):
            p = P*t+1
            s = P*(p-1)
            a = s+1
            for q in (p-1, p):
                for d in (P-2,P-1,P):
                    if d == 0:
                        continue
                    b = d*a+1
                    W, H = (p+s)*b+a-p, (q+t)*b+a-q
                    args = 3*H+1,3*W+2,3*b,3*a
                    top = d*(p+s)*(q+t)+p+s+t+p-2
                    n = top-int(d < P-(q == p))
                    high, plan = bounds(*args)
                    self.assertEqual((high, plan.count), (n,n))
                    self.assertTrue(verify(*args,n,plan))
                    if d == P and q == p-1:
                        self.assertTrue(plan.last_phase)
                    if P <= 4:
                        self.assert_layout(args,n)
                    else:
                        for k in (0,n//2,n-1):
                            self.assertTrue(verify_grids(*args,1,[plan.tile_at(k)]))

    def test_half_turn(self):
        for k, d in ((2,2), (3,2), (13,5), (2**256+3,2**300+1)):
            p, z = 3*k+1, 2*k+1
            q = p-1
            a = (p+z)*3+1
            b = d*a+3
            Q, R = 2*p+z, q+3
            W, H, n = Q*b+a-p*3, R*b+a-q*3, d*Q*R+Q+8
            for args in ((W,H,a,b), (7*H,7*W+3,7*a,7*b)):
                grids = split_grids(*args)
                self.assertEqual(len(grids), 17)
                self.assertTrue(verify_grids(*args,n,grids))
                self.assertFalse(verify_grids(*args,n+1,grids))
                check(*args,n,grids)
                self.assertEqual(bounds(*args)[0], n)

    def test_invalid(self):
        args, n = family(4, 4)
        plan = bounds(*args)[1]
        for bad in (None, False, replace(plan, p=plan.p+1),
                    replace(plan, q=True), replace(plan, a=1),
                    replace(plan, transpose=1), replace(plan, split=1),
                    replace(plan, cut=-1), replace(plan, stacks=True),
                    replace(plan, t=1.0), replace(plan, frame=True)):
            self.assertFalse(verify(*args,n,bad))
        for fn, size in ((plan.tile_at,plan.count), (plan.grid_at,plan.groups)):
            for i in (-1, size, True, 1.0):
                with self.assertRaises(IndexError):
                    fn(i)
        for args0 in ((20,20,2,4), (7,5,7,9), (1000,1000,5,7)):
            self.assertEqual(bounds(*args0), (None, None))
            self.assertFalse(verify(*args0, 1, plan))
        with self.assertRaises(ValueError):
            verify(*args,0,plan)

    def test_small_oracle(self):
        for a in range(2,6):
            for b in range(a+1,11):
                if gcd(a,b) != 1:
                    continue
                for W in range(b,12):
                    for H in range(b,W+1):
                        args = W,H,a,b
                        upper, plan = bounds(*args)
                        if plan is None:
                            continue
                        self.assertTrue(can_place(*args,plan.count), args)
                        self.assertFalse(can_place(*args,upper+1), args)
                        self.assertTrue(verify(*args,plan.count,plan))


if __name__ == "__main__":
    unittest.main()
