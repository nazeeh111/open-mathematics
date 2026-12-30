"""Unit checks for the crossed-board tests and tile access."""

import unittest
from math import gcd

from crossed_fractional import audit
from crossed_slots import FourteenPlan, Plan, Slots, Tile, decide, maximum, tile_at


class CrossedTests(unittest.TestCase):
    def test_opening(self):
        self.assertEqual(maximum(211, 109, 7, 9), 364)
        self.assertEqual(maximum(274, 109, 7, 9), 474)
        self.assertEqual(tile_at(211, 109, 7, 9, 364, 1), Tile(0, 0, 9, 7))
        self.assertEqual(tile_at(274, 109, 7, 9, 474, 1), Tile(0, 0, 9, 7))
        self.assertFalse(decide(211, 109, 7, 9, 365))
        self.assertTrue(decide(274, 109, 7, 9, 474))
        self.assertEqual(audit(expand=True), (365, 200, 165))

    def test_row_failure(self):
        for m in (0, 9, 2**83):
            z = Slots(13, 18, 5, m)
            self.assertEqual((z.v, z.E, z.z(1)), (1, 5, 3))
            self.assertFalse(z.row_test)
            self.assertEqual(maximum(z.W, z.H, 13, 18), z.n - 1)

    def test_levels(self):
        z = Slots(13, 18, 7, 5)
        self.assertEqual([z.z(i) for i in range(z.s + 1)], [0, 3, 1, 4])
        self.assertEqual(z.threshold, 5)
        self.assertEqual(maximum(1249, 397, 13, 18), 2118)
        self.assertEqual(maximum(1483, 397, 13, 18), 2516)
        self.assertEqual(maximum(1431, 451, 13, 18), 2757)
        self.assertEqual(maximum(1665, 451, 13, 18), 3209)

    def test_pair_geometry(self):
        z = Slots(18, 23, 14, 9)
        p = z.construction()
        self.assertEqual(z.savings, 2)
        self.assertEqual((z.W, z.H, z.n), (4177, 806, 8132))
        self.assertEqual([p.lift(i) for i in range(7)], [0, 4, 1, 5, 9, 6, 10])
        self.assertEqual([p.vertex(i) for i in range(7)], [0, 4, 9, 5, 1, 6, 10])
        self.assertEqual(p.bridge(2), Tile(1386, 369, 253, 414))
        self.assertEqual(p.bridge(4), Tile(2538, 23, 253, 414))
        rectangles = set(p.objects())
        for cell in [(1638, 368, 1, 1), (2538, 437, 1, 1)]:
            self.assertIn(cell, rectangles)

    def test_larger_height(self):
        self.assertTrue(decide(101, 78, 5, 7, 225))
        self.assertFalse(decide(66, 78, 5, 7, 147))
        self.assertEqual(maximum(66, 78, 5, 7), 146)
        self.assertFalse(decide(66, 78, 5, 7, 148))
        self.assertTrue(decide(66, 78, 5, 7, 146))
        self.assertRaises(ValueError, tile_at, 66, 78, 5, 7, 147, 1)
        self.assertEqual(tile_at(66, 78, 5, 7, 146, 1), Tile(0, 0, 7, 5))

    def test_taller_ranges(self):
        for q in (2, 3, 10, 2**67):
            for e in (3, 8, 2**149):
                for l in (2, e):
                    a, b, k = q * e + 1, q * (e + 1) + 1, q * (l - 1) + 1
                    z = Slots(a, b, k, l)
                    self.assertEqual((z.E, z.A, z.s, z.eta), (e, e + 1, l, 0))
                    self.assertGreater(z.v, z.B)
                    self.assertEqual(z.savings, l - 1)
                    self.assertTrue(z.floor_fits)
                    self.assertFalse(decide(z.W - z.p, z.H, a, b, z.n - z.H))
        z = Slots(12, 19, 8, 4)
        self.assertEqual((z.s, z.threshold), (4, 5))
        self.assertFalse(z.floor_fits)
        self.assertEqual(maximum(z.W, z.H, z.a, z.b), z.n-1)
        x = Slots(19, 27, 11, 4)
        self.assertEqual((x.s, x.eta), (5, 2))
        self.assertEqual(x.necessary, 5)
        self.assertFalse(x.floor_fits)
        y = Slots(25, 36, 14, 5)
        self.assertEqual((y.threshold, y.necessary), (5, 5))
        self.assertTrue(y.floor_fits)
        self.assertTrue(y.double)
        z = Slots(18, 23, 13, 5)
        self.assertEqual((z.eta, z.unpaid, z.threshold, z.necessary), (2, 0, 6, 6))
        self.assertFalse(z.floor_fits)
        self.assertIsNone(Slots(31, 45, 17, 6).floor_fits)

    def test_fourteen(self):
        for g in (2, 5, 2**88):
            E = 4*g + 1
            for u in (1, 2, 2**72):
                A = u*E + 4
                a, b = 3*E - g, 3*A - (1+u*g)
                for m in (5, 6, 2**33):
                    z = Slots(a, b, 14, m)
                    self.assertEqual((z.s, z.unpaid, z.threshold, z.necessary), (6, 1, 5, 5))
                    self.assertFalse(Slots(a, b, 14, 4).floor_fits)
                    self.assertTrue(z.floor_fits)
                    self.assertEqual(maximum(z.W, z.H, a, b), z.n)
                    plan = z.construction()
                    self.assertEqual(len(plan.grids), 405 + 2*(m>5))
                    for rank in (1, z.n // 2, z.n):
                        x, y, w, h = z.tile_at(rank)
                        self.assertTrue(0 <= x <= z.W - w and 0 <= y <= z.H - h)
                        self.assertEqual(tile_at(z.H, z.W, a, b, z.n, rank), Tile(y, x, h, w))


    def test_direct_staircase_on_fourteen_family(self):
        special = Slots(25, 36, 14, 5)
        self.assertEqual((special.threshold, special.staircase_threshold), (5, 6))
        self.assertRaisesRegex(ValueError, "width index at least 6", Plan, special)
        self.assertIsInstance(special.construction(), FourteenPlan)
        self.assertEqual(special.tile_at(4448), Tile(399, 25, 36, 25))

        for m in (6, 7):
            z = Slots(25, 36, 14, m)
            self.assertIsInstance(z.construction(), FourteenPlan)
            p = Plan(z)
            self.assertEqual((p.threshold, p.W, p.H), (6, 6026, 2089))
            self.assertEqual(p.cut(z.s) + z.T, p.W)
            self.assertEqual(p.read(4447), Tile(5990, 1488, 36, 25))
            # Every normalized tile, including the appended strip, must be
            # inside the board and disjoint from all earlier tiles.
            occupied = [0] * z.H
            for i in range(z.n):
                x, y, w, h = p.read(i)
                self.assertIn((w, h), ((z.a, z.b), (z.b, z.a)))
                self.assertTrue(0 <= x <= z.W - w and 0 <= y <= z.H - h)
                bits = ((1 << w) - 1) << x
                for row in range(y, y + h):
                    self.assertFalse(occupied[row] & bits)
                    occupied[row] |= bits
            self.assertEqual(sum(z.W - r.bit_count() for r in occupied), 14)
            self.assertRaises(IndexError, p.read, z.n)

    def test_marked_runs(self):
        for h in (2, 3, 4, 9, 2**139):
            for q in (2, 3, 4, 2**71):
                a, b = q * (2*h + 1) + 2, q * (3*h + 2) + 3
                k, m = q * (h+1) + 2, 2*h + 1
                z = Slots(a, b, k, m)
                self.assertEqual((z.s, z.limit, z.savings), (h+2, 3, 2))
                self.assertEqual(z.threshold, m)
                self.assertEqual(z.triples, max(0, h-3) if q >= 4 else 0)
                self.assertEqual(z.necessary, m-z.triples)
                self.assertTrue(z.floor_fits)
                lower = Slots(a, b, k, z.necessary - 1)
                self.assertFalse(lower.floor_fits)
                self.assertFalse(decide(lower.W, lower.H, a, b, lower.n))
                prior = Slots(a, b, k, m-1)
                if z.triples:
                    self.assertIsNone(prior.floor_fits)
                else:
                    self.assertFalse(prior.floor_fits)
                self.assertIsInstance(z.tile_at(1), Tile)

    def test_scaling_and_transposition(self):
        for args in [(7, 9, 4, 2), (13, 18, 9, 6), (18, 23, 14, 9), (5, 7, 3, 2)]:
            z = Slots(*args)
            n = z.n - int(not z.floor_fits)
            for g in (1, 17, 2**512):
                W, H, a, b = z.W * g + g - 1, z.H * g + g // 2, z.a * g, z.b * g
                for A, B, trans in ((W, H, False), (H, W, True)):
                    for u, v in ((a, b), (b, a)):
                        self.assertEqual(maximum(A, B, u, v), n)
                        for rank in (1, n // 2, n):
                            x, y, r, s = (q * g for q in z.tile_at(rank, n))
                            expected = Tile(y, x, s, r) if trans else Tile(x, y, r, s)
                            self.assertEqual(tile_at(A, B, u, v, n, rank), expected)

    def test_large_family(self):
        for u in (1, 2, 3, 11, 2**37, 2**170):
            z = Slots(5 * u + 3, 5 * u + 8, 5 * u - 1, 3 * u)
            self.assertEqual(z.savings, u - 1)
            self.assertEqual(z.threshold, 3 * u)
            self.assertEqual(z.n, maximum(z.W, z.H, z.a, z.b))
            self.assertEqual(z.n - z.H - 1, maximum(z.W - z.p, z.H, z.a, z.b))
            p = z.construction()
            self.assertEqual(p.cut(z.s) + z.T, z.W)
            self.assertEqual(p.count(z.s), z.k)
            for rank in (1, z.n // 3, z.n - 1, z.n):
                x, y, w, h = z.tile_at(rank)
                self.assertTrue(0 <= x <= z.W - w and 0 <= y <= z.H - h)
                self.assertIn((w, h), ((z.a, z.b), (z.b, z.a)))

    def test_large_group(self):
        t = 2**512
        z = Slots(3 * t + 1, 4 * t + 1, 2 * t, 3)
        self.assertEqual((z.s, z.threshold, z.savings), (2, 3, 0))
        self.assertTrue(z.floor_fits)
        self.assertEqual(z.construction().group(1).length, t)
        self.assertIsInstance(z.tile_at(z.n), Tile)

    def test_long_eligible_runs(self):
        for e in (9, 11, 15, 21, 37, 101, 2001, 2**183+1):
            u = (e-1) // 2
            z = Slots(6*u+1, 9*u, 3*u+2, u+2)
            self.assertEqual(z.eta, u-1)
            self.assertEqual(z.unpaid, (u-1)//3)
            self.assertTrue(z.floor_fits)

    def test_fractional_table(self):
        for e in [3, 11, 2**177]:
            n, h, v = audit(2 * e + 1, 2 * e + 3)
            self.assertEqual(n, h + v)
        self.assertRaises(ValueError, audit, 5, 7)

    def test_validation(self):
        for args in [
            (7, 9, 5, -1),
            (7, 9, 6, 2),
            (9, 7, 1, 2),
            (7, 7, 1, 1),
            (True, 7, 1, 1),
        ]:
            self.assertRaises(ValueError, Slots, *args)
        for args in [(211, 109, 7, 9, False), (1, 1, 1, 1, 1), (109, 109, 7, 12, 140)]:
            self.assertRaises(ValueError, decide, *args)
        z = Slots(7, 9, 4, 2)
        for rank in (0, True, -1, z.n):
            self.assertRaises(IndexError, z.tile_at, rank, z.n - 1)
        for n in (0, True, z.n, z.n + 1):
            self.assertRaises(ValueError, z.tile_at, 1, n)
        self.assertRaises(ValueError, z.construction)

    def test_floor_sums(self):
        seen = 0
        for a in range(3, 31):
            for b in range(3, 31):
                if gcd(a, b) > 1 or 2 * pow(a, -1, b) >= b:
                    continue
                for k in range(1, min(a, b) - 1):
                    z = Slots(a, b, k, 0)
                    levels = [j * a % z.E for j in range(z.s)]
                    self.assertEqual(z.row_test, max(levels) <= z.v)
                    marked = [j for j in range(1, z.s) if levels[j] <= z.limit]
                    self.assertEqual(z.savings, len(marked))
                    eta = (
                        sum(t <= z.v - 2 * z.E for t in levels[1:])
                        if z.b // z.A == 2
                        else 0
                    )
                    self.assertEqual(z.eta, eta)
                    self.assertEqual(z.singletons, sum(t <= z.v - z.B for t in levels))
                    triples = 0
                    if z.b // z.A >= 4 and z.B <= z.v and z.limit < z.E:
                        triples = sum(
                            min(levels[j-1:j+2]) > z.limit for j in range(2, z.s - 1)
                        )
                    self.assertEqual(z.triples, triples)
                    run, count = 0, 0
                    if z.b // z.A == 2:
                        for t in levels[1:]:
                            if t <= z.v - 2*z.E:
                                run += 1
                                if run == 3:
                                    run = 0
                                    count += 1
                            else:
                                run = 0
                    self.assertEqual(z.unpaid, count)
                    if k <= 16:
                        self.assertEqual(z.necessary, z.threshold)
                    self.assertLessEqual(z.necessary, z.threshold)
                    for j in range(1, z.s + 1):
                        self.assertEqual(
                            z.eligible(j),
                            sum(i * a % z.E <= z.limit for i in range(1, j + 1)),
                        )
                    for rank, j in enumerate(marked, 1):
                        self.assertEqual(z.select(rank), j)
                    seen += 1
        self.assertGreater(seen, 1500)


if __name__ == "__main__":
    unittest.main(verbosity=2)
