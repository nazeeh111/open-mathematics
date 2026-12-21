"""Bounded checks of the sample-order verifier on the original inputs."""
import unittest
from dataclasses import replace
from unittest.mock import patch

from audit_order import (example, interleaved, many_pairs, one_pass, serial,
                         state_check)
from audit_turns import check
from classify import classify
from cyclic import verify_grids
from effective import decide
from mixed_strip import SearchLimit
from ordered_columns import Ordered, six_grids, threshold
from paired_pass import Pairs, target
from pass_bounds import PassSchedule, grids, optimum_plan, upper, verify_plan
from test_cyclic import replay as cells
from turns import circle


class SampleOrder(unittest.TestCase):
    def test_one_pass(self):
        self.assertEqual(one_pass(6, 3), (174, 111))

    def test_anchor(self):
        for d, j in ((3, 0), (3, 1), (4, 7), (2**701, 2**877)):
            b = 9*d+4
            W, H = (5+9*j)*b+1, 8*b+24
            n = 40*d+31+j*H
            for args in ((W, H, 9, b), (7*H+6, 7*W+1, 7*b, 63)):
                gs = six_grids(*args)
                self.assertEqual(len(gs), 6 if j else 4)
                self.assertEqual(upper(*args), n)
                self.assertEqual(optimum_plan(*args).count, n)
                self.assertEqual(grids(*args), gs)
                check(*args, n, gs)
                self.assertFalse(verify_grids(*args, n+1, gs))
            if d == 3:
                cells(self, W, H, 9, b, n, six_grids(W, H, 9, b))
        for n, ok in ((423, True), (424, False)):
            self.assertEqual(decide(435, 272, 9, 31, n), ok)
            q = classify(435, 272, 9, 31, n)
            self.assertEqual(q.result, "YES" if ok else "NO")
            self.assertEqual(q.proof, "sample order")
        self.assertIsNone(six_grids(434, 272, 9, 31))

    def test_two_phase_groups(self):
        # Completing each pass before beginning another misses all three.
        for ell in (4, 5, 6):
            self.assertFalse(serial(7, 4, -1, 3, ell, 3*ell, 2, 5))
            args = interleaved(ell)
            self.assertEqual(target(*args, -1).pairs, 4)
            self.assertEqual(optimum_plan(*args).method, "pairs")
            self.assertEqual(state_check(args), (167, 12))

    def test_cost_of_a_pair(self):
        args = 900982673, 5199, 6, 869
        plan = optimum_plan(*args)
        self.assertEqual(plan.method, "pairs")
        self.assertEqual(plan.count, 898390663)
        check(*args, plan.count, grids(*args))
        self.assertIsNone(upper(*args))

    def test_product_ties(self):
        for args, flags in (
                ((1024003, 22, 4, 5), (False, True)),
                ((1024013, 22, 4, 5), (True, True)),
                ((1433605, 30, 4, 7), (True, False)),
                ((3500022, 48, 5, 7), (False, False))):
            plus, minus = (target(*args, s) for s in (1, -1))
            self.assertEqual((bool(plus.kind()), bool(minus.kind())), flags)
            if any(flags):
                self.assertIsNone(upper(*args))
                self.assertEqual(optimum_plan(*args).count, plus.board.upper)
                check(*args, plus.board.upper, grids(*args))
            else:
                self.assertEqual(upper(*args), plus.board.upper-1)

    def test_cost_threshold(self):
        for t in (2, 4, 12, 2**201):
            for ok in (False, True):
                args = example(t, ok)
                p = threshold(*args)
                self.assertEqual((p.minimum, p.h), (2*t, 2*t-int(not ok)))
                q = optimum_plan(*args)
                self.assertEqual(q.count, p.board.upper-int(not ok))
                self.assertEqual(verify_plan(*args, p.board.upper, q), ok)
                self.assertEqual(upper(*args), None if ok else q.count)
                if ok:
                    self.assertEqual(PassSchedule(*args).frames, 6*t-1)
                if t == 4 and ok:
                    state_check(args)
        self.assertFalse(serial(9, 5, 1, 3, 5, 24, 1, 6))
        self.assertTrue(serial(9, 5, 1, 3, 5, 33, 1, 6))

    def test_unequal_schedules(self):
        for s in (-1, 1):
            for t in (3, 6):
                args = many_pairs(t, s)
                p = target(*args, s)
                self.assertEqual(p.pairs % t, 2 if s == 1 else 0)
                self.assertEqual(p.kind(), "pairs")
                state_check(args)
        args = 1511654739, 250, 9, 32
        p = target(*args, -1)
        self.assertEqual((p.beta, p.c, p.pairs, p.rho), (5, -1, 13, 6))
        state_check(args)

    def test_no_expansion(self):
        t = 2**400
        for args, length in ((many_pairs(t, -1), 24*t-4),
                             (many_pairs(t, 1), 16*t+23),
                             (example(t, True), 6*t-1)):
            with patch.object(Ordered, "state", side_effect=AssertionError), \
                    patch.object(Pairs, "state", side_effect=AssertionError):
                p = optimum_plan(*args)
                self.assertTrue(verify_plan(*args, p.count, p))
                self.assertFalse(verify_plan(*args, p.count+1, p))
                for bad in (replace(p, count=p.count+1), replace(p, sign=True),
                            replace(p, H=p.H-1), replace(p, method="")):
                    self.assertFalse(verify_plan(*args, 1, bad))
                sch = PassSchedule(*args)
            self.assertEqual(sch.frames, length)
            for i in (0, length//2, length-1):
                box = sch.grid_at(i, 0, sch.runs(i)-1)
                self.assertGreater(box.rows*box.columns, 0)
            for bad in (True, length, -1):
                with self.assertRaises(IndexError):
                    sch.parts(bad)
            with self.assertRaises(SearchLimit):
                grids(*args, max_slots=0)

    def test_positive_loss(self):
        # W and W+b have equal b residues. The unrounded product at W
        # is excluded, and W+b has a positive congruence correction.
        for w, e in ((15615180001, 0), (15615182976, 3)):
            args = w, 26787, 9, 2975
            earlier = circle(*args)
            self.assertEqual(earlier.error, e)
            p = optimum_plan(*args)
            self.assertEqual(p.method, "circle")
            self.assertEqual(p.count, earlier.lower)
            self.assertTrue(verify_plan(*args, p.count, p))
            if e == 0:
                self.assertEqual(upper(*args), p.count)
            else:
                self.assertEqual(p.count, earlier.upper)

    def test_padding_in_circle(self):
        args = 245912, 2578397184679, 49179, 48
        s = PassSchedule(*args)
        self.assertEqual(s.plan.method, "circle")
        slots = [s.grid_at(i, j, k) for i in range(s.frames)
                 for j in range(s.parts(i)) for k in range(s.runs(i, j))]
        self.assertEqual(slots.count(None), 2)
        actual = tuple(g for g in slots if g is not None)
        self.assertEqual(actual, grids(*args))
        self.assertEqual(len(actual), 2478)
        self.assertEqual(s.count, 268599424078)
        check(*args, s.count, actual)

    def test_width_does_not_exclude(self):
        # The isolated single pass is legal but the general width
        # reserve is unavailable. This cannot imply nonexistence.
        W, H, a, b = 14*40+1, 8*40+33, 9, 40
        p = threshold(W, H, a, b)
        self.assertEqual(p.h, p.minimum)
        self.assertIsNone(upper(W, H, a, b))
        self.assertIsNone(optimum_plan(W, H, a, b))


if __name__ == "__main__":
    unittest.main()
