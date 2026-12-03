"""Exhaustive finite checks of exact leaf budgets under parity substitution."""
from fractions import Fraction
from functools import cache
from itertools import product
import unittest

from test_fourier_value import bent, restricted_lift


@cache
def moment(table, q):
    if len(set(table)) == 1:
        return Fraction(1)
    def split(i):
        branches = [tuple(v for x, v in enumerate(table) if (x >> i) & 1 == b)
                    for b in range(2)]
        return Fraction(q, 2) * sum(moment(child, q) for child in branches)
    return min(split(i) for i in range(len(table).bit_length() - 1))


class ExactLift(unittest.TestCase):
    def test_lifting_and_moment_formulas(self):
        for w in range(1, 5):
            q = 1 << w
            for complete, expected in (
                (False, Fraction(q + q*q, 2)**2),
                (True, Fraction(q**3 + q**4, 2)),
            ):
                base = tuple(bent(x, complete) for x in range(16))
                self.assertEqual(moment(base, q), expected)
                if w <= 2:
                    lifted = tuple(restricted_lift(w, {}, complete))
                    self.assertEqual(moment(lifted, 2), expected)
            self.assertEqual(Fraction(q + q*q, 2)**4 < q**7, w <= 3)

    def test_exact_product_interleaving(self):
        tables = list(product((-1, 1), repeat=4))
        for left in tables:
            for right in tables:
                joined = tuple(left[x & 3] * right[x >> 2] for x in range(16))
                for q in (2, 4):
                    self.assertEqual(moment(joined,q), moment(left,q)*moment(right,q))
