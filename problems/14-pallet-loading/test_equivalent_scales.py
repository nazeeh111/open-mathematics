"""Regression tests of strict and limiting profile equivalences."""
from fractions import Fraction as Q
from math import floor
import unittest

import equivalent_scales as eq
import scale_bounds as base


class ExactChanges(unittest.TestCase):
    def check(self, args, value, attained):
        result = eq.common(*args)
        self.assertEqual(result.value, value)
        self.assertEqual(result.attained, attained)
        count, point = eq.rounded(*args)
        self.assertEqual(count, floor(value))
        self.assertTrue(eq.verify(*args, count+1, (point,)))
        self.assertEqual(eq.verify(*args, count+1, (result.point,)), attained)
        self.assertEqual(point.ratios()[0], point.ratios()[1])

    def test_limit(self):
        for d in (1, (1 << 2001)+1):
            for W, H in ((39, 15), (15, 39)):
                for a, b in ((4, 5), (5, 4)):
                    args = (W*d+d-1, H*d, a*d, b*d)
                    self.check(args, Q(86, 3), False)
                    self.assertIsNotNone(eq.orientations(*args, 28))
                    pair = eq.exclusion(*args, 29)
                    self.assertTrue(eq.verify(*args, 29, pair))
        self.assertEqual(eq.ratios(39,4,5), (Q(6,5),Q(9,7)))
        self.assertEqual(eq.ratios(15,4,5), (Q(3,4),Q(4,3)))
        self.assertFalse(eq.verify(39,15,4,5,28,(base.Scale(False,1,1,1,1),)))

    def test_examples(self):
        self.check((1189,841,37,26), Q(19736,19), True)
        self.check((164,135,23,7), Q(137), False)
        self.check((109,109,7,12), Q(141), False)
        self.check((14,13,3,4), Q(15), True)
        self.assertEqual(eq.orientations(164,135,7,23,137), (102,112))
        self.assertIsNone(base.orientations(164,135,7,23,137))
        self.assertEqual(eq.orientations(109,109,7,12,141), (66,75))
        self.assertEqual(eq.orientations(24,22,3,5,35), (20,20))
        self.assertIsNone(eq.orientations(14,13,3,4,15))

    def test_huge(self):
        k = 1 << 1000
        self.check((39+48*k,15+18*k,4+5*k,5+6*k), Q(86,3), False)
        W, H = 2**1600+11, 3**1200+19
        self.check((W,H,1,1), W*H, True)
        for n in (W*H, W*H+1):
            result = eq.exclusion(W,H,1,1,n)
            self.assertEqual(result is None, n == W*H)
            self.assertEqual(eq.verify(W,H,1,1,n,result), n > W*H)

    def test_domain(self):
        self.assertRaises(ValueError, eq.common, 2, 5, 2, 3)
        self.assertRaises(ValueError, eq.ratios, 5, True, 2)
        self.assertRaises(ValueError, eq.ratios, 7, -3, 1)
        self.assertFalse(eq.verify(5,6,3,4,9,()))
        self.assertFalse(eq.verify(5,6,3,4,9,(base.Scale(True,0,1,1,4),)))
        self.assertFalse(eq.verify(5,6,3,4,9,("invalid",)))
