"""Decision, certificate and individual tile tests for the width threshold."""
from dataclasses import replace
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from audit_width_threshold import capacities, check
from cyclic import Grid, verify_grids
from width_threshold import Plan, _point, bounds, decide, threshold, verify


def board(beta, s, d, q):
    a = beta*s+1
    b = d*a+1
    return q*b+1, beta*b+(d+a-s)*a, a, b


def grids(plan):
    return [g for i in range(plan.slots) if (g := plan.grid_at(i))]


class WidthTests(TestCase):
    def test_boundaries(self):
        for beta in range(2, 8):
            for s in range(1, 4):
                a = beta*s+1
                h = a-s
                Q = (h+1)*(a-1)+(s-1)*a*(beta % 2 == 0)
                self.assertEqual(threshold(beta, s), Q)
                for d in (h, h+5):
                    for q in (s-1, Q-a, Q, Q+a):
                        args = W, H, a, b = board(beta, s, d, q)
                        n = W*H//(a*b)-int(q < Q)
                        optimum, plan = bounds(*args)
                        self.assertEqual((optimum, plan.count), (n, n))
                        self.assertFalse(verify(*args, n+1, plan))
                        self.assertFalse(decide(*args, n+1))
                        if n:
                            self.assertTrue(verify(*args, n, plan))
                            self.assertTrue(decide(*args, n))
                        boxes = grids(plan)
                        check(*args, n, boxes)
                        if q >= Q:
                            self.assertTrue(4*h <= len(boxes) <= 20*h-12)
                        for index in (-1, plan.slots, True):
                            with self.assertRaises(IndexError):
                                plan.grid_at(index)
                        for index in (-1, n, True):
                            with self.assertRaises(IndexError):
                                plan.tile_at(index)

    def test_examples(self):
        for W, H, a, b, n in (
                (257, 62, 5, 16, 198), (337, 62, 5, 16, 261),
                (1248, 206, 7, 43, 853), (1549, 206, 7, 43, 1060),
                (4097, 382, 9, 64, 2716), (4673, 382, 9, 64, 3099),
                (45523, 4245, 100, 711, 2716), (51922, 4245, 100, 711, 3099)):
            for args in ((W, H, a, b), (H*7+4, W*7+5, b*7, a*7)):
                optimum, plan = bounds(*args)
                self.assertEqual(optimum, n)
                self.assertTrue(verify(*args, n, plan))
                boxes = grids(plan)
                check(*args, n, boxes)
                at = 0
                for g in boxes:
                    for shift in {0, g.rows*g.columns-1}:
                        row, col = divmod(shift, g.columns)
                        self.assertEqual(plan.tile_at(at+shift),
                                         Grid(g.x+col*g.w, g.y+row*g.h, g.w, g.h, 1, 1))
                    at += g.rows*g.columns
                self.assertEqual(at, n)
                if n <= 261:
                    check(*args, n, (plan.tile_at(i) for i in range(n)))

    def test_capacity_equivalence_does_not_preserve_area_bound(self):
        # The model attains 53. Both capacity lists transfer to a new pallet
        # whose area floor is 54. Its optimum is still exactly 53.
        self.assertEqual(capacities(43, 3, 7), capacities(100, 7, 16))
        self.assertEqual(capacities(26, 3, 7), capacities(61, 7, 16))
        self.assertEqual(43*26//(3*7), 53)
        self.assertEqual(100*61//(7*16), 54)
        for transposed, rotate, g in product((False, True), (False, True), (1, 11)):
            walls = 100*g+g//2, 61*g+g//3
            tile = 7*g, 16*g
            args = (walls[::-1] if transposed else walls) + (tile[::-1] if rotate else tile)
            optimum, plan = bounds(*args)
            self.assertEqual(optimum, 53)
            self.assertEqual((plan.W, plan.H, plan.a, plan.b), (43, 26, 3, 7))
            self.assertEqual((plan.short, plan.long, plan.transpose), (7, 16, transposed))
            self.assertTrue(verify(*args, 53, plan))
            self.assertTrue(decide(*args, 53))
            self.assertFalse(verify(*args, 54, plan))
            self.assertFalse(decide(*args, 54))
            self.assertTrue(verify_grids(*args, 53, grids(plan)))
            check(*args, 53, (plan.tile_at(i) for i in range(53)))

    def test_coordinate_maximum(self):
        # Compare with every feasible number of long sides. Include both
        # signs of a*rem - short and coordinates below the first long side.
        for a, short, d in product((3, 5, 7), (2, 7, 10), (2, 6)):
            b = d*a+1
            for rem in range(1, short):
                long = d*short+rem
                for x in range((a+1)*b+1):
                    image = max(j*long+short*((x-j*b)//a) for j in range(x//b+1))
                    self.assertEqual(_point(x, a, short, d, rem), image)

    def test_vacancy_columns(self):
        # The complete figure and its two enlarged changes.
        args = 337, 62, 5, 16
        count, plan = bounds(*args)
        empty = [set(range(62)) for _ in range(337)]
        for i in range(count):
            g = plan.tile_at(i)
            for x in range(g.x, g.x+g.w):
                for y in range(g.y, g.y+g.h):
                    empty[x].remove(y)
        self.assertEqual({x: row for x, row in enumerate(empty) if row},
                         {64: set(range(42, 46)), 80: {25}, 208: set(range(37, 41)),
                          256: {20}, 272: set(range(32, 36))})

    def test_invalid(self):
        for args in ((15, 12, 2, 5), (45523, 4245, 100, 701), (52, 54, 8, 8)):
            self.assertEqual(bounds(*args), (None, None))
            self.assertIsNone(decide(*args, 1))
        args = 337, 62, 5, 16
        _, plan = bounds(*args)
        for damaged in (replace(plan, s=1), replace(plan, beta=3), replace(plan, d=5),
                        replace(plan, q=plan.q+1), replace(plan, transpose=0),
                        replace(plan, short=6), replace(plan, long=17), None):
            self.assertFalse(verify(*args, 1, damaged))
        for n in (0, True, -1):
            with self.assertRaises(ValueError):
                decide(*args, n)
        for beta, s in ((False, 1), (2, True), (1, 2), (2, 0)):
            with self.assertRaises(ValueError):
                threshold(beta, s)

    def test_huge(self):
        for beta in (2, 2**512, 2**512+1):
            s = 2**512
            a = beta*s+1
            for q in (threshold(beta, s)-a, threshold(beta, s)):
                args = board(beta, s, a-s, q)
                with patch.object(Plan, "_grids", side_effect=AssertionError):
                    n, plan = bounds(*args)
                    self.assertTrue(verify(*args, n, plan))
                    self.assertTrue(decide(*args, n))
                    self.assertFalse(verify(*args, n+1, plan))
                for t in (0, n//3, n//2, n-1):
                    self.assertTrue(verify_grids(*args, 1, [plan.tile_at(t)]))
