"""End-to-end checks for the effective decision promises."""
from math import gcd
import unittest

from cyclic import bar_bound
from effective import decide, six_maximum
from mixed_strip import SearchLimit
from test_cyclic import can_place
from wall_words import word_core


class TestEffective(unittest.TestCase):
    def test_small(self):
        yes = no = stopped = 0
        for W in range(1, 9):
            for H in range(1, W+1):
                for a in range(1, 7):
                    for b in range(a, 9):
                        if gcd(a, b) != 1:
                            continue
                        n = W*H//(a*b)
                        for t in {max(1, n-1), max(1, n), n+1}:
                            args = W, H, a, b, t
                            try:
                                answer = decide(*args)
                            except SearchLimit:
                                stopped += 1
                                continue
                            self.assertEqual(answer, can_place(*args), args)
                            yes += answer
                            no += not answer
        self.assertGreater(min(yes, no), 50)
        self.assertEqual(stopped, 0)

    def test_large(self):
        for a in (4, 5, 6, 2**500+1):
            b = a*2**251-1
            H = 4*b+3
            j = 2**1000+7
            W = 3*b+1+a*b*j
            n = 12*2**251+H*j
            for args in ((W, H, a, b), (7*H+2, 7*W+3, 7*b, 7*a)):
                self.assertTrue(decide(*args, n, exhaustive=True))
                self.assertFalse(decide(*args, n+1, exhaustive=True))
                if a <= 6:
                    self.assertEqual(six_maximum(*args, exhaustive=True), n)
        with self.assertRaises(ValueError):
            six_maximum(100, 101, 7, 8)
        with self.assertRaises(ValueError):
            decide(1, 1, 2, 3, 0)
        with self.assertRaises(ValueError):
            decide(3, 4, 2, 3, 1, exhaustive=1)

    def test_first_excess(self):
        # Three z=3 or z=2 negative-sign cases outside the old circle tests.
        for ell, m, F in ((2, 4, 3), (3, 4, 2), (3, 5, 5)):
            a, b = 5, 5*2**300+ell
            H = (m+1)*b-F
            D = 10
            Q = 5*2**400+3*pow(ell, -1, a) % a
            W = Q*b-D
            n, r = divmod(W*H-D*F-3*b, a*b)
            self.assertEqual(r, 0)
            self.assertTrue(decide(W, H, a, b, n, exhaustive=True))
            self.assertFalse(decide(W, H, a, b, n+1, exhaustive=True))
        # At excess one both shortening and the orientation count apply.
        b = 6*2**140+1
        W, H = (6*2**270+1)*b+3, 6*b+7
        n = (W*H-bar_bound(W, H, b))//(6*b)
        c = word_core(W, H, 6, b, n)
        self.assertEqual((c.excess, c.mu_floor), (1, 1))
        with self.assertRaises(SearchLimit):
            decide(W, H, 6, b, n)

    def test_area_and_strips(self):
        for a in range(1, 7):
            b = 2**200*a+1
            for W, H in ((97, 19), (2*a*b, b-1), (34*a*a*b+20, 5*a*b+12)):
                n = (W*H-max(bar_bound(W, H, a), bar_bound(W, H, b)))//(a*b)
                if H < b:
                    n = (W//b)*(H//a)
                self.assertEqual(six_maximum(W, H, a, b, exhaustive=True), n)
                self.assertFalse(decide(W, H, a, b, n+1))


if __name__ == "__main__":
    unittest.main()
