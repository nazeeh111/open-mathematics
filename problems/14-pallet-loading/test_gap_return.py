"""Regressions for interval selection, modular costs and both layouts."""
from dataclasses import replace
from math import gcd
import unittest
from unittest.mock import patch

from audit_turns import check
from classify import classify
from cyclic import verify_grids
from gap_ladder import ladder, ladder_grids, verify_ladder
from gap_return import (gap_last, gap_maximum, gap_plan, gap_upper, verify_gap,
                        _choices, _data, _rigid, _single_finish)
from gap_schedule import GapSchedule, gap_grids
from mixed_strip import SearchLimit
from sample_peaks import projection
from turns import _cover, circle_upper


def family(h, long=False):
    a = 4*h+1
    b = (4*a*a if long else h+2)*a + 2*h
    Q = 800*a**4+1 if long else 2*h+1
    return Q*b-4*h, (3*h+1)*b-h*(2*h-1), a, b


def exact_layout(args, count, boxes):
    check(*args, count, boxes)
    if not verify_grids(*args, count, boxes):
        raise ArithmeticError("failed original input check")


class IntervalTests(unittest.TestCase):
    def test_three_probes(self):
        for j in (0, 1, 5, 2**521):
            W, H, N = 164+119*j, 115, 157+115*j
            for args in ((W, H, 7, 17), (5*H+4, 5*W+1, 85, 35)):
                p = ladder(*args)
                self.assertEqual((p.lower, p.upper, p.steps.layers), (N, N, 2))
                self.assertTrue(verify_ladder(*args, N, p))
                self.assertFalse(verify_ladder(*args, N+1, p))
                self.assertEqual(gap_upper(*args), N)
                gs = ladder_grids(*args)
                self.assertEqual(len(gs), 9)
                exact_layout(args, N, gs)
        self.assertIsNone(circle_upper(164, 115, 7, 17))
        self.assertFalse(projection(164, 115, 7, 17, 158).excluded())
        self.assertEqual(classify(164, 115, 7, 17, 157).result, "YES")
        self.assertEqual(classify(164, 115, 7, 17, 158).proof, "interval selection")
        self.assertEqual(gap_upper(130, 115, 7, 17), 124)

    def test_huge(self):
        h = 2**1200
        W, H, a, b = args = family(h)
        N = (W*H-4*h*h*(2*h-1)-2*h*b)//(a*b)
        p = ladder(*args)
        self.assertEqual((p.lower, p.upper, p.slots), (N, N, 3*h+4))
        with patch.object(type(p), "grid_at", side_effect=AssertionError):
            self.assertTrue(verify_ladder(*args, N, p))
        for i in (0, 1, h, 2*h, 3*h-1, 3*h, 3*h+1, 3*h+2):
            self.assertTrue(verify_grids(*args, 1, (p.grid_at(i),)))
        self.assertIsNone(p.grid_at(3*h+3))
        for i in (True, -1, 3*h+4):
            with self.assertRaises(IndexError):
                p.grid_at(i)
        with self.assertRaises(SearchLimit):
            ladder_grids(*args)

    def test_huge_schedule(self):
        args = family(2**183, True)
        p = gap_plan(*args)
        self.assertEqual(p.lower, ladder(*args).lower)
        self.assertTrue(verify_gap(*args, p.lower, p))
        z = GapSchedule(*args)
        self.assertGreater(z.moves, 2**182)
        for i in (0, 1, z.moves//2, z.moves-1):
            for j in range(z.parts(i)):
                for k in range(z.runs(i, j)):
                    g = z.grid_at(i, j, k)
                    if g is not None:
                        self.assertTrue(verify_grids(*args, 1, (g,)))
        with self.assertRaises(SearchLimit):
            gap_grids(*args, max_slots=7)

    def test_small_repetitions(self):
        for h in range(1, 20):
            W, H, a, b = family(h)
            for Q in (0, 1, 2*h-1):
                w = W+b*Q
                p = ladder(w, H, a, b)
                self.assertEqual(p.lower, p.upper)
                exact_layout((w, H, a, b), p.lower, ladder_grids(w, H, a, b))

    def test_guards(self):
        args = (164, 115, 7, 17)
        p = ladder(*args)
        for bad in (False, replace(p, weight=True), replace(p, beta=True),
                    replace(p, lower=158), replace(p, steps=replace(p.steps, z=3)),
                    replace(p, board=replace(p.board, sign=1))):
            self.assertFalse(verify_ladder(*args, 157, bad))
        self.assertFalse(verify_ladder(163, 115, 7, 17, 157, p))
        args = (251000497, 2507, 5, 502)
        z = gap_plan(*args)
        for bad in (None, replace(z, lower=z.lower+1), replace(z, error=2),
                    replace(z, move=replace(z.move, index=True)),
                    replace(z, steps=replace(z.steps, layers=True))):
            self.assertFalse(verify_gap(*args, z.lower, bad))
        self.assertFalse(verify_gap(*args, z.upper+1, z))
        self.assertIsNone(gap_upper(4, 9, 2, 3))
        self.assertIsNone(gap_plan(164, 115, 7, 17))
        self.assertIsNone(ladder(10, 9, 7, 5))
        with self.assertRaises(ValueError):
            gap_last(*args)
        with self.assertRaises(ValueError):
            gap_maximum(4, 9, 2, 3)

    def test_long(self):
        for W, H, a, b, n in ((251000497, 2507, 5, 502, 250700495),
                              (2639180567, 6869, 7, 1374, 1884854575)):
            for args in ((W, H, a, b), (3*H+1, 3*W+2, 3*b, 3*a)):
                p = gap_plan(*args)
                self.assertEqual((p.lower, p.upper, gap_maximum(*args)), (n, n, n))
                self.assertEqual(gap_upper(*args), n)
                self.assertEqual(classify(*args, n+1).result, "NO")
                self.assertEqual(classify(*args, n).result, "YES")
                exact_layout(args, n, gap_grids(*args))
                exact_layout(args, n, ladder_grids(*args))

    def test_band_allocation(self):
        # Two stacks of two bands. The total budget is 14. Each stack
        # must receive 1 mod 12 in the first case and 4 mod 12 in the next.
        for W, rho, passed in ((114778052485, 1, True), (114778031728, 4, False)):
            args = W, 76108, 12, 6919
            z = gap_plan(*args)
            s, t = z.steps, z.board
            self.assertEqual((z.beta, s.k, t.D, W % t.a, t.error), (4, 2, 14, rho, 2))
            self.assertTrue(_rigid(t, z.beta, s, 2))
            self.assertEqual(_single_finish(t, z.beta, s), passed)
            self.assertEqual(z.error, 2 if passed else 14)
            self.assertEqual(z.lower, z.upper)
            self.assertEqual(z.lower, gap_upper(*args))
            exact_layout(args, z.lower, gap_grids(*args))
        # The residue requirement may also exceed the total displacement.
        p = gap_plan(32024068048, 40026, 10, 4003)
        self.assertEqual((p.steps.layers, p.beta, p.error), (2, 2, 12))

    def test_cost_threshold(self):
        for args, G, T in (((251000500, 2007, 5, 502), 2, 3),
                           ((2694883793, 5610, 7, 1403), 2, 4)):
            p = gap_plan(*args)
            self.assertEqual((p.move.cost, p.steps.cutoff(p.board), p.steps.mixed),
                             (1, G, T))

    def test_central_residues_close_the_old_gap(self):
        args = (2860598462502, 411563, 19, 27438)
        z = gap_plan(*args)
        self.assertEqual(z.upper, z.lower+1)
        self.assertGreater(z.error, z.steps.cutoff(z.board)+1)
        with self.assertRaises(ValueError):
            gap_maximum(*args, exhaustive=True)
        # The old interval still has slack. A separate upper proof decides it.
        answer = classify(*args,z.upper)
        self.assertEqual((answer.result,answer.proof),("NO","central residue bound"))
        self.assertEqual(answer.witness.upper,z.lower)
        lower = classify(*args,z.lower)
        self.assertEqual((lower.result,lower.proof),("YES","26 central grids"))
        self.assertEqual(len(lower.witness),26)
        exact_layout(args,z.lower,lower.witness)
        self.assertTrue(verify_gap(*args, z.lower, z))
        self.assertFalse(verify_gap(*args, z.upper, z))
        args = (1313351197670, 137589, 17, 19656)
        z = gap_plan(*args)
        self.assertEqual(z.error, z.steps.cutoff(z.board)+1)
        with self.assertRaises(SearchLimit):
            gap_maximum(*args)

    def test_costs_by_enumeration(self):
        tested = 0
        for a in range(4, 15):
            for ell in range(1, a):
                if gcd(a, ell) != 1:
                    continue
                b = 4*a**3+ell
                for m in range(3, a+1):
                    tau, z = min((-i*b % a, i) for i in range(1, m))
                    for beta in range(1, z):
                        L, k = min((i*b % a, i) for i in range(1, beta+1))
                        if k*tau+z*L != a:
                            continue
                        for h in range(1, m//z+1):
                            q, left = divmod(m-h*z, k)
                            F = q*L-h*tau
                            if left or F <= 0:
                                continue
                            for D in (a+ell, 2*a, 1+m):
                                w = (800*a**4+1)*b-D
                                t, _, be, s = _data(w, (m+beta)*b-F, a, b)
                                self.assertEqual((s.layers, be, s.q), (h, beta, q))
                                self.assertLess(h*tau, L)
                                single = next(x for x in _choices(t, s) if x.kind == "single")
                                cost = min((i*h*tau + min((D-i*b) % a, (i*b-D) % a), i)
                                           for i in range(1, a+1))
                                self.assertEqual((single.cost, single.index), cost)
                                cover = min(i+j for i in range(1, a+1) for j in range(a+1)
                                            if ((D-i*b) % a == 0 if j == 0 else
                                                (D-i*b) % a + (D-j*b) % a <= D))
                                self.assertEqual(sum(_cover(D, b, a)), cover)
                                if s.layers == 1 and s.c == 1 or q >= s.copies and D >= a+ell:
                                    self.assertLessEqual(min(x.cost for x in _choices(t, s)),
                                                         s.cutoff(t))
                                tested += 1
        self.assertGreater(tested, 1000)


if __name__ == "__main__":
    unittest.main()
