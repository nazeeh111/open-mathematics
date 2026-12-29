"""Original dimensions, numerical stress cases and faults in the slot records."""

import unittest

from audit_turns import check

from projection_grids import realize


class ProjectedGrids(unittest.TestCase):
    def test_huge_strips(self):
        a = 3
        b = 2**2048 + 1
        c = 2**1024
        d = 2**2200 + 7
        W = c * b
        H = d * a + c * b
        # Vertical tiles need a multiple of a in width.
        count = W // a
        h = ((0, c, 0, d),)
        t = (d * a + 2) % b
        v = ((d * a // b, c, 0, count),)
        n = c * (d + count)
        for shift in (0, 1, b - 1):
            g = realize(7 * W + 2, 7 * H + 1, 7 * b, 7 * a, n, shift, t, h, v)
            self.assertIsNotNone(g)
            self.assertLess(sum(map(len, g)), 200)
            check(7 * W + 2, 7 * H + 1, 7 * b, 7 * a, n, g[0] + g[1])
            self.assertIsNone(realize(W, H, a, b, n + 1, shift, t, h, v))

    def test_only_one_orientation(self):
        b = 2**521 - 1
        m = (1 << 280) + 3
        W = 2 * m
        for p in (b - 1, 0, W):
            for row in (0, b - 1):
                g = realize(W, b, 2, b, 1, p, row, (), ((0, 1, 0, m),))
                self.assertIsNotNone(g)
                self.assertEqual(g[0], ())
                check(W, b, 2, b, m, g[1])
        self.assertIsNone(realize(1, b, 2, b, 1, 0, 0, (), ((0, 1, 0, 1),)))

    def test_clipping(self):
        # This family forces switches between full runs seen on many rows.
        for a, b in ((2, 43), (8, 1031), (24, (1 << 104) + 1)):
            W, H = 9 * b, 51 * b
            t = 0
            for p in (5 * a, b // 2):
                h = tuple((i, 1, 0, H // a) for i in range(1, 8))
                for ok in (True, False):
                    if ok:
                        v = ((2, 45, p + 1 * a, 1), (5, 39, p + b + 2 * a, 1))
                    else:
                        v = ((2, 45, p + 1 + 3 * a, 1), (5, 39, p + 2 * b + 1, 1))
                    g = realize(W, H, a, b, 1, p, t, h, v)
                    self.assertEqual(g is not None, ok)
                    self.assertEqual(realize(H, W, b, a, 1, t, p, v, h) is not None, ok)
                    if g:
                        check(W, H, a, b, 7 * (H // a) + 84, g[0] + g[1])

    def test_defects(self):
        h = ((0, 2, 0, 2),)
        good = realize(10, 10, 2, 5, 4, 1, 2, h, ())
        self.assertIsNotNone(good)
        for bad in (
            True,
            None,
            1,
            ((0, 1, 2),),
            ((0, 1, 0, 2, 3),),
            ((0, 1, 0, True),),
            ((0, 2, 0, 0),),
            ((0, 2, -1, 1),),
            ((1, 2, 0, 1),),
            ((0, 1, 0, 1), (0, 1, 1, 1)),
            ((0, 1, 0, 1 << 4000),),
        ):
            self.assertIsNone(realize(10, 10, 2, 5, 1, 1, 2, bad, ()))
        for p in (-1, 1.0, True, 5):
            self.assertIsNone(realize(10, 10, 2, 5, 1, p, 2, h, ()))
        self.assertIsNone(realize(10, 10, 2, 5, 1, 1, 2, h, ((0, 1, 0, 1),)))
        with self.assertRaises(ValueError):
            realize(0, 10, 2, 5, 1, 1, 2, h, ())

    def test_square(self):
        g = realize(101, 113, 10, 10, 110, 0, 0, ((0, 10, 0, 4),), ((4, 7, 0, 10),))
        self.assertIsNotNone(g)
        check(101, 113, 10, 10, 110, g[0] + g[1])


if __name__ == "__main__":
    unittest.main()
