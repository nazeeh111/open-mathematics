"""Check the new arithmetic tests independently of the public dispatcher."""
from dataclasses import replace
import unittest

from audit_phases import family, movements, replay
from audit_turns import check
from band_walk import route, verify_route
from classify import classify
from cyclic import verify_grids
from effective import decide
from mixed_strip import SearchLimit
from per_pass import passes
from phase_bounds import (PhaseSchedule, eight_grids, grids, optimum_plan,
                          upper, verify_plan)
from sample_peaks import projection
from signed_bands import Strip
from test_cyclic import replay as cells
from turns import circle


class Movements(unittest.TestCase):
    def test_state_graph(self):
        n, ok = movements(4, 4, 4)
        self.assertEqual(n, 7500)
        self.assertGreater(ok, 0)

    def test_missing_position(self):
        # Aggregate costs admit forward 4, backward 6 as two full
        # rotations, but the fourth packet needed at an intermediate
        # state is unavailable.
        self.assertIsNone(route(7, 3, 3, 2, 4, 6, 0))
        p = route(7, 4, 3, 2, 4, 6, 0)
        self.assertEqual(p.cycle, 2)
        replay(p)
        self.assertIsNone(route(9, 5, 4, 2, 4, 3, 2))
        self.assertIsNone(route(11, 7, 5, 7, 1, 1, 1))

    def test_direct_access(self):
        r = 2**350
        W, _, a, b = family(r)
        D = -W % b
        args = (a, 21*r+2, 3, 21*r+1, D, b-D, W % a)
        p = route(*args)
        self.assertTrue(verify_route(*args, p))
        self.assertEqual((p.u, p.v, p.turns), (-7*r, -2, 7*r+3))
        self.assertFalse(verify_route(*args, replace(p, v=2)))
        self.assertFalse(verify_route(*args, replace(p, cycle=False)))
        self.assertFalse(verify_route(*args[:-1], 0, p))
        self.assertEqual(p.turn(0)[4], -4*a**3)
        self.assertEqual(abs(p.turn(p.turns-1)[4]), 12*r+2)
        for i in (-1, True, p.turns):
            with self.assertRaises(IndexError):
                p.turn(i)
        with self.assertRaises(ValueError):
            route(5, 2, True, 1, 0, 0, 0)

    def test_binary_search(self):
        a = 2**401+1
        # Use 2*2**377 forward triples and 2**377 backward groups of two,
        # with the latter advancing the prefix by two.
        n = 8*2**377
        u, v = 2**378, -(2**377)
        f, g = u*5, -v*(a-5)
        p = route(a, n, 3, 2, f, g, 5)
        self.assertIsNotNone(p)
        self.assertEqual(p.turns, abs(u)+abs(v))
        self.assertEqual(p.turn(p.turns-1)[2:5], (n-2, 2, 5-a))
        self.assertIsNone(route(a, n, 3, 2, f-1, g, 5))


class PhaseDecisions(unittest.TestCase):
    def test_sharp_family(self):
        for d, j in ((1, 0), (1, 1), (2, 7), (50, 1), (2**501, 2**750)):
            a, b = 7, 7*d+3
            W, H = (13+7*j)*b-4, 8*b-1
            count = 104*d+37+j*H
            for args in ((W, H, a, b), (13*H+8, 13*W+9, 13*b, 13*a)):
                gs = eight_grids(*args)
                self.assertEqual(len(gs), 10 if j else 8)
                self.assertEqual(upper(*args), count)
                check(*args, count, gs)
                self.assertFalse(verify_grids(*args, count+1, gs))
            if d == 1:
                cells(self, W, H, a, b, count, eight_grids(W, H, a, b))
        self.assertIsNone(eight_grids(56, 79, 7, 10))
        self.assertIsNone(eight_grids(196, 79, 7, 11))
        self.assertFalse(projection(196, 79, 7, 10, 221).excluded())
        for n, ok in ((220, True), (221, False)):
            self.assertEqual(decide(196, 79, 7, 10, n), ok)
            self.assertEqual(classify(196, 79, 7, 10, n).result, "YES" if ok else "NO")

    def test_sharp_mixed_cases(self):
        for args, issued in (
                ((251002006, 2509, 5, 502), True),
                ((251002005, 2509, 5, 502), False),
                ((2643027682, 6882, 7, 1376), True),
                ((2643020803, 6882, 7, 1376), False),
                ((2643022179, 11009, 7, 1376), True)):
            earlier = circle(*args)
            p = optimum_plan(*args)
            self.assertEqual(p.count, earlier.upper-int(not issued))
            self.assertTrue(verify_plan(*args, p.count, p))
            self.assertTrue(verify_plan(*args, 1, p))
            self.assertFalse(verify_plan(*args, p.count+1, p))
            self.assertFalse(verify_plan(*args, 1, replace(p, count=p.count+1)))
            self.assertFalse(verify_plan(*args, 1, replace(p, error=bool(p.error))))
            self.assertFalse(verify_plan(*args, 1, replace(p, method="unknown")))
            self.assertEqual(upper(*args), p.count)
        self.assertEqual(p.method, "full gap")
        check(*args, p.count, grids(*args))

    def test_short_full_gap(self):
        for W, H, a, b, n in ((90, 41, 5, 8, 92), (14, 89, 7, 11, 16),
                              (91, 100, 7, 11, 118)):
            for args in ((W, H, a, b), (9*H+4, 9*W+8, 9*b, 9*a)):
                p = optimum_plan(*args)
                self.assertEqual(p.method, "full gap")
                self.assertEqual(upper(*args), n)
                self.assertTrue(verify_plan(*args, n, p))
                self.assertFalse(verify_plan(*args, n+1, p))
                check(*args, n, grids(*args))
                self.assertEqual(grids(*args)[0], PhaseSchedule(*args).grid_at(0, 0, 0))

    def test_return_capacity(self):
        for args in ((572119199, 931, 9, 109), (460991999, 1618, 7, 240),
                     (263150022, 860, 7, 137)):
            s = PhaseSchedule(*args)
            t = s.layout.board
            p = passes(t, s.plan.beta)
            self.assertTrue(p.reverse > 0)
            self.assertTrue(p.possible(t))
            self.assertEqual(s.count, t.upper)
            check(*args, s.count, grids(*args))
        # A rejection here would require a stronger price condition.
        outside = Strip(900982673, 5199, 6, 869, -1)
        self.assertIsNone(passes(outside, 3))
        # D=1, F=3, beta=4, m=3. At equality the four bands
        # require a backward motion, and no such step is funded.
        a, b = 7, 1373
        W, H = 800*a**4*b-1, 7*b-3
        t = Strip(W, H, a, b, -1)
        self.assertEqual(t.error, 0)
        p = passes(t, 4)
        self.assertFalse(p.possible(t))
        self.assertEqual(upper(W, H, a, b), t.upper-1)
        self.assertEqual(optimum_plan(W, H, a, b).count, t.upper-1)

    def test_optional_and_corrections(self):
        for (W, H, a, b), method in (
                ((32056079171, 32064, 10, 4007), "two gaps"),
                ((200886858203, 114291, 13, 8792), "gap pair"),
                ((5763795834438, 1000221, 21, 37046), "gap mixed"),
                ((2639190954, 8245, 7, 1374), "one size"),
                ((547317310825, 351376, 15, 13514), "full traversals")):
            args = 9*H+4, 9*W+7, 9*b, 9*a
            p = optimum_plan(*args)
            self.assertEqual(p.method, method)
            check(*args, p.count, grids(*args))
            with self.assertRaises(SearchLimit):
                grids(*args, max_slots=1)
        with self.assertRaises(ValueError):
            grids(*args, max_slots=False)
        with self.assertRaises(ValueError):
            verify_plan(*args, 0, p)

    def test_paired_large_cases(self):
        for r in (1, 2**1200):
            W, H, a, b = family(r)
            p = PhaseSchedule(W, H, a, b)
            q = PhaseSchedule(W+a, H, a, b)
            self.assertEqual(p.plan.error, 1)
            self.assertEqual(q.plan.error, a+1)
            self.assertEqual(q.count-p.count, a)
            self.assertEqual(p.frames, 7*r+7)
            for t in (p, q):
                for i in (1, t.frames//2, t.frames-2):
                    t.grid_at(i, t.parts(i)-1, 0)
                for x in (-1, t.frames, True, 2.0):
                    with self.assertRaises(IndexError):
                        t.parts(x)
                with self.assertRaises(IndexError):
                    t.grid_at(0, 0, t.runs(0, 0))
        self.assertIsNone(optimum_plan(19, 19, 4, 5))
        with self.assertRaises(ValueError):
            PhaseSchedule(19, 19, 4, 5)


if __name__ == "__main__":
    unittest.main()
