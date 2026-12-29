"""Exact rational tests, including very large placements with no expansion."""

import unittest
from fractions import Fraction
from itertools import product
from random import Random

from unit_obstacles import (
    Grid,
    Region,
    aligned,
    as_unit_grids,
    decode,
    encode,
    estimate,
    frozen_region,
    snap,
    verify,
)


def rooms(n):
    xs = (0, Fraction(2, 3), n, n + Fraction(2, 3))
    ys = (0, n, 2 * n)
    allowed = frozenset(((0, 0), (1, 0), (1, 1), (2, 1)))
    return Region(xs, ys, allowed)


def frame():
    xs = (0, Fraction(9, 2), Fraction(15, 2), Fraction(25, 2))
    ys = (0, Fraction(13, 4), Fraction(25, 4), Fraction(19, 2))
    return Region(xs, ys, frozenset(product(range(3), repeat=2)) - {(1, 1)})


class Check(unittest.TestCase):
    def test_two_offsets(self):
        for n in (1, 3, 4, 2**17, 2**1000, 2**4096):
            p = rooms(n)
            exact = (Grid(0, 0, n, n), Grid(Fraction(2, 3), n, n, n))
            self.assertTrue(verify(p, 2 * n * n, exact))
            self.assertFalse(verify(p, 2 * n * n + 1, exact))
            self.assertEqual(decode(p, encode(p, exact)), exact)
            est = estimate(p)
            self.assertTrue(verify(p, est.lower, est.grids))
            self.assertEqual(est.references, 2 * n * n)
            self.assertLessEqual(2 * n * n - est.lower, 16)
            self.assertEqual(est.upper, 2 * n * n)
            if n > 1:
                single = (Grid(0, 0, n, n), Grid(1, n, n - 1, n))
                self.assertTrue(verify(p, 2 * n * n - n, single))
                self.assertFalse(verify(p, 2 * n * n, single))

    def test_hole(self):
        p = frame()
        e = estimate(p)
        self.assertEqual((e.references, e.lower, e.upper), (99, 67, 109))
        self.assertTrue(verify(p, 67, e.grids))
        self.assertEqual(len(e.grids), 24)
        self.assertTrue(verify(p, 67, decode(p, encode(p, e.grids))))
        self.assertFalse(verify(p, 1, [Grid(0, 0, 12, 9)]))
        q = Region((0, 1, 2, 3), (0, 1, 2, 3), p.cells)
        self.assertFalse(verify(q, 1, [Grid(0, 0, 3, 3)]))
        self.assertTrue(
            verify(
                q,
                8,
                [
                    Grid(0, 0, 3, 1),
                    Grid(0, 1, 1, 1),
                    Grid(2, 1, 1, 1),
                    Grid(0, 2, 3, 1),
                ],
            )
        )

    def test_touches(self):
        region = Region(
            (-8, 0, 2, 5), (-4, -1, 2), frozenset(((0, 0), (0, 1), (1, 1), (2, 0)))
        )
        good = (Grid(-8, -4, 8, 3), Grid(-8, -1, 10, 3), Grid(2, -4, 3, 3))
        self.assertTrue(verify(region, 63, good))
        self.assertEqual(decode(region, encode(region, good)), good)
        self.assertFalse(verify(region, 63, good + (Grid(-1, -1, 1, 1),)))
        self.assertFalse(verify(region, 0, [Grid(-1, -3, 2, 1)]))
        self.assertFalse(verify(region, 0, [Grid(-9, -3, 1, 1)]))
        self.assertFalse(verify(region, 0, [Grid(Fraction(3, 2), -1, 1, 1)]))
        self.assertTrue(verify(region, 0, []))

    def test_slack(self):
        p = Region((0, 100, 101), (-1, 0, 9), frozenset(product(range(2), repeat=2)))
        grids = [Grid(10, 0, 25, 1), Grid(47, 0, 40, 8)]
        moved = snap(p, grids)
        self.assertEqual(moved, (Grid(1, 0, 1, 7), Grid(3, 0, 96, 8)))
        self.assertTrue(verify(p, 775, moved))
        self.assertEqual(decode(p, encode(p, grids)), moved)

    def test_small_addresses(self):
        rng = Random(8123)
        for _ in range(200):
            width = rng.randint(10**23, 10**26)
            height = rng.randint(10**23, 10**26)
            denominator = 2 ** rng.randint(4, 210)
            delta = Fraction(rng.randint(1, denominator - 1), denominator)
            xs = (-width - 1, -width, delta, width)
            ys = (-height - 1, -height, 1 - delta, height)
            region = Region(xs, ys, frozenset(product(range(3), repeat=2)))
            gs = []
            for i in range(4):
                for j in range(4):
                    x, y = i * (width // 5) + delta, j * (height // 5) + 1 - delta
                    gs.append(
                        Grid(
                            x,
                            y,
                            rng.randint(2, width // 6),
                            rng.randint(2, height // 6),
                        )
                    )
            code = encode(region, gs)
            self.assertTrue(
                all(abs(t) <= 2 * len(gs) + 1 for row in code for _, _, t in row)
            )
            recovered = decode(region, code)
            self.assertTrue(verify(region, sum(g.count for g in gs), recovered))
            self.assertEqual(len(recovered), len(gs))
            e = estimate(region)
            self.assertTrue(verify(region, e.lower, e.grids))
            self.assertLessEqual(
                e.upper - e.lower, 4 * (len(region.cells) + len(xs) * len(ys))
            )

    def test_even_and_odd(self):
        odd = frozen_region(6, 4, 2, 4, [Grid(1, 0, 1, 2)])
        even = frozen_region(6, 4, 2, 4, [Grid(0, 0, 1, 2)])
        self.assertEqual(aligned(even), (Grid(2, 0, 1, 1),))
        self.assertRaises(ValueError, aligned, odd)
        assert not verify(odd, 1, [Grid(2, 0, 1, 1)])
        self.assertRaises(ValueError, frozen_region, 6, 4, 2, 4, [Grid(3, 0, 1, 2)])
        self.assertRaises(ValueError, frozen_region, 6, 4, 2, 4, [Grid(0, 0, 1, 2)] * 2)
        self.assertRaises(ValueError, as_unit_grids, [Grid(0, 0, 0, 3)], 2, 4)
        a = 2**2048
        huge = frozen_region(6 * a + 1, 4 * a, 2, 4, [Grid(0, 0, a, 2 * a)])
        plan = aligned(huge)
        self.assertTrue(verify(huge, a * a, plan))
        self.assertEqual(plan, (Grid(2 * a, 0, a, a),))
        rational = frozen_region(
            Fraction(13, 3), 2, Fraction(1, 2), 1, [Grid(Fraction(1, 3), 0, 3, 4)]
        )
        self.assertTrue(
            verify(
                rational,
                4,
                as_unit_grids([Grid(Fraction(10, 3), 0, 2, 2)], Fraction(1, 2), 1),
            )
        )

    def test_invalid(self):
        p = rooms(3)
        for g in (
            Grid(0, 0, 0, 1),
            Grid(0, 0, True, 1),
            Grid(0.0, 0, 2, 2),
            None,
            (-1, -1, 1, 1),
        ):
            self.assertFalse(verify(p, 0, [g]))
        self.assertRaises(ValueError, snap, p, [Grid(Fraction(1, 3), 1, 1, 1)])
        self.assertRaises(ValueError, snap, p, [Grid(-1, 0, 1, 1)])
        self.assertRaises(ValueError, Region, (0, 0), (0, 1), frozenset())
        self.assertRaises(ValueError, Region, (0, 2), (0, 1), frozenset(((1, 1),)))
        self.assertRaises(ValueError, Region, (0, 2.0), (0, 1), frozenset())
        for bad in (
            None,
            [[(), 1, 1, 1]],
            [[(-1, 0, 1)] * 4],
            [[(0, 0, 9)] * 4],
            [[(0, 0, 0)] * 4],
            [[(0, 0, 0), (0, 1, 0), (0, 0, 0), (1, 0, 0)]],
        ):
            self.assertRaises(ValueError, decode, p, bad)


if __name__ == "__main__":
    unittest.main()
