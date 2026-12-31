"""Regressions for reporting only attained upper bounds as optima."""
import unittest

from other_side import PartialPacking


class Results(unittest.TestCase):
    def test_floor_excluded_without_matching_packing(self):
        cases = (
            ((9, 7, 5, 1, 0), (100, 41, 65)),
            ((9, 7, 5, 0, 0), (37, 41, 24)),
            ((11, 9, 6, 0, 0), (111, 116, 130)),
        )
        for args, expected in cases:
            with self.subTest(args=args):
                o = PartialPacking(*args)
                self.assertEqual((o.W, o.H, o.floor), expected)
                self.assertIs(o.decision, False)
                self.assertIsNone(o.n)
                self.assertIsNone(o.optimum)
                self.assertIsNone(o.kind)
                with self.assertRaises(IndexError):
                    o.tile(0)

    def test_floor_excluded_with_matching_packing(self):
        o = PartialPacking(9, 7, 5, 0, 1)
        self.assertIs(o.decision, False)
        self.assertEqual((o.floor, o.n, o.optimum), (61, 60, 60))
        self.assertEqual(o.kind, 'one below')
        cells = set()
        for k in range(o.n):
            x, y, w, h = o.tile(k)
            self.assertEqual({w,h}, {7,9})
            self.assertTrue(0 <= x <= o.W-w and 0 <= y <= o.H-h)
            for i in range(x, x+w):
                for j in range(y, y+h):
                    self.assertNotIn((i,j), cells)
                    cells.add((i,j))
        self.assertEqual(len(cells), 60*63)

    def test_floor_unknown_even_with_packing(self):
        o = PartialPacking(9, 7, 5, 1, 1)
        self.assertIsNone(o.decision)
        self.assertEqual(o.n, o.floor-1)
        self.assertIsNone(o.optimum)
        self.assertEqual(o.kind, 'one below')

    def test_floor_attained(self):
        for args, kind in [((9,7,4,1,1), 'diagonal'), ((17,15,11,4,4), 'inner')]:
            with self.subTest(args=args):
                o = PartialPacking(*args)
                self.assertIs(o.decision, True)
                self.assertEqual((o.n,o.optimum), (o.floor,o.floor))
                self.assertEqual(o.kind, kind)


if __name__ == '__main__':
    unittest.main()
