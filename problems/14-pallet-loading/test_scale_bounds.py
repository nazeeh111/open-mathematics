"""Binary scale bounds on the original five integers."""
from dataclasses import asdict
from fractions import Fraction as F
from json import dumps, loads
from unittest import TestCase

from scale_bounds import (Scale, common, exclusion, inequality, orientations,
                          positive_pair, upper, verify, verify_pair)


class TestScales(TestCase):
    def check_count(self, dims, best):
        self.assertEqual(upper(*dims), best)
        if best:
            self.assertIsNone(exclusion(*dims, best))
            self.assertIsNotNone(orientations(*dims, best))
        proof = exclusion(*dims, best + 1)
        self.assertIsNotNone(proof)
        self.assertLessEqual(len(proof), 2)
        self.assertTrue(verify(*dims, best + 1, proof))
        self.assertIsNone(orientations(*dims, best + 1))
        if best:
            self.assertFalse(verify(*dims, best, proof))

    def test_positive_pair(self):
        for dims, n in (((1, 1, 1, 1), 2), ((5, 5, 2, 2), 5),
                        ((9, 8, 2, 5), 7), ((14, 13, 3, 4), 15),
                        ((164, 135, 23, 7), 137), ((1189, 841, 37, 26), 1039)):
            pair = positive_pair(*dims, n)
            self.assertTrue(verify_pair(*dims, n, pair))
            self.assertFalse(verify_pair(*dims, n-1, pair))
            self.assertIsNone(positive_pair(*dims, n-1))
        self.assertTrue(verify(1, 1, 1, 1, 2, ()))
        self.assertFalse(verify_pair(1, 1, 1, 1, 2, ()))
        q = (Scale(False, 2, 1, 3, 1),)
        self.assertTrue(verify(9, 8, 2, 5, 7, q))
        self.assertFalse(verify_pair(9, 8, 2, 5, 7, q))
        bad = (Scale(False, 0, 1, 1, 1),)
        self.assertFalse(verify_pair(9, 8, 2, 5, 7, bad))
        with self.assertRaises(ValueError):
            positive_pair(1, 4, 1, 3, 2)

    def test_two_scales(self):
        dims = 14, 13, 3, 4
        self.check_count(dims, 14)
        self.assertEqual(common(*dims)[0], 15)
        self.assertEqual(orientations(*dims, 14), (6, 10))
        left = Scale(False, 5, 4, 3, 2)
        right = Scale(False, 7, 4, 3, 2)
        self.assertEqual(inequality(*dims, left).restrict(15, 0, 15), (10, 15))
        self.assertEqual(inequality(*dims, right).restrict(15, 0, 15), (0, 8))
        for rule in left, right:
            self.assertFalse(verify(*dims, 15, (rule,)))
        self.assertTrue(verify(*dims, 15, (left, right)))

    def test_paper_sizes(self):
        dims = 1189, 841, 37, 26
        self.check_count(dims, 1038)
        value, rule = common(*dims)
        self.assertEqual(value, F(19736, 19))
        self.assertTrue(verify(*dims, 1039, (rule,)))
        self.assertEqual(orientations(*dims, 1038), (212, 590))
        for *board, optimum in (
            (1189, 841, 74, 52, 258), (1189, 841, 52, 37, 516),
            (841, 594, 52, 37, 258), (841, 594, 37, 26, 518),
            (594, 420, 52, 37, 128), (594, 420, 37, 26, 258)
        ):
            self.check_count(board, optimum)

    def test_unique_split_and_limits(self):
        self.assertEqual(orientations(43, 26, 3, 7, 53), (24, 24))
        self.assertEqual(orientations(26, 43, 7, 3, 53), (29, 29))
        self.assertEqual(orientations(899, 1479, 19, 29, 2413), (932, 1793))
        self.assertIsNone(exclusion(899, 1479, 19, 29, 2413))

    def test_domains(self):
        for *dims, n in ((11, 19, 2, 2, 45), (7, 12, 3, 9, 2),
                         (11, 10, 4, 8, 2), (11, 11, 8, 7, 1),
                         (1, 2, 3, 5, 0), (10, 4, 8, 8, 0),
                         (42, 13, 2, 3, 91)):
            self.check_count(dims, n)
        for x in (0, -2, True, "3", None, 1.0):
            with self.assertRaises(ValueError):
                exclusion(43, 26, 3, 7, x)

    def test_reject_malformed(self):
        q = Scale(False, 5, 4, 3, 2)
        for z in (None, [q], (q, q, q), (None,), ((False, 5, 4, 3, 2),),
                  (Scale(None, 0, 1, 0, 1),), (Scale(1, 1, 2, 3, 4),),
                  (Scale(True, 2, -2, 5, 1),), (Scale(False, -1, 1, 2, 3),),
                  (Scale(False, 1.0, 1, 2, 3),), (Scale(False, 2, 0, 1, 1),)):
            self.assertFalse(verify(14, 13, 3, 4, 15, z))
        proof = exclusion(14, 13, 3, 4, 15)
        data = loads(dumps([asdict(s) for s in proof]))
        self.assertTrue(verify(14, 13, 3, 4, 15, tuple(Scale(**v) for v in data)))

    def test_scaling_and_orders(self):
        for g in (1, 3, 1 << 2000):
            w, h = 14 * g + g - 1, 13 * g + g // 2
            for W, H in ((w, h), (h, w)):
                for a, b in ((3*g, 4*g), (4*g, 3*g)):
                    self.check_count((W, H, a, b), 14)

    def test_both_walls_huge(self):
        b = (1 << 1024) + 1
        x = (1 << 2048) + 1
        dims = (x*b + 1, (x+1)*b + 1, b, 1)
        best = (dims[0]*dims[1] - 1) // b
        self.assertEqual(common(*dims)[0], best)
        self.check_count(dims, best)
