"""Run exact finite checks with python3 -m unittest -v test_nae_compilation."""

from fractions import Fraction
from itertools import product
import unittest


def nae_probability(a, b, c):
    return a + b + c - a * b - a * c - b * c


def potential(q):
    center = Fraction(2, 3)
    if q <= center:
        return Fraction(7, 5) * (center - q) / center
    return (q - center) / (1 - center)


def pin_extrema(depth, base=Fraction(1, 2)):
    """Return exact min/max P(output=1) for every exact pin budget."""
    denominator = base.denominator
    table = [(base.numerator, base.numerator), (0, denominator)]
    for _ in range(depth):
        child_width = len(table) - 1
        parent = [(denominator**3, 0) for _ in range(3 * child_width + 1)]
        for i in range(child_width + 1):
            for j in range(i, child_width + 1):
                for k in range(j, child_width + 1):
                    pins = i + j + k
                    lo, hi = parent[pins]
                    for a, b, c in product(table[i], table[j], table[k]):
                        prob = denominator * (
                            denominator * (a + b + c) - (a * b + a * c + b * c)
                        )
                        lo, hi = min(lo, prob), max(hi, prob)
                    parent[pins] = (lo, hi)
        table = parent
        denominator **= 3
    return tuple((Fraction(lo, denominator), Fraction(hi, denominator)) for lo, hi in table)


def nae_tree(depth, point):
    if depth == 0:
        return point & 1
    width = 3 ** (depth - 1)
    count = sum(nae_tree(depth - 1, point >> (i * width)) for i in range(3))
    return int(0 < count < 3)


def exhaustive_extrema(depth):
    width = 3**depth
    size = 1 << width
    labels = [nae_tree(depth, point) for point in range(size)]
    table = [(Fraction(1), Fraction(0)) for _ in range(width + 1)]
    for restriction in product((-1, 0, 1), repeat=width):
        free = sum(1 << i for i, value in enumerate(restriction) if value == -1)
        ones = sum(1 << i for i, value in enumerate(restriction) if value == 1)
        remaining = free
        positives = labels[ones]
        while remaining:
            positives += labels[ones | remaining]
            remaining = (remaining - 1) & free
        probability = Fraction(positives, 1 << free.bit_count())
        pins = width - free.bit_count()
        lo, hi = table[pins]
        table[pins] = (min(lo, probability), max(hi, probability))
    return tuple(table)


class NAECompilationTest(unittest.TestCase):
    def test_27_rational_corners(self):
        corners = (Fraction(0), Fraction(2, 3), Fraction(1))
        for point in product(corners, repeat=3):
            with self.subTest(point=point):
                self.assertLessEqual(
                    Fraction(21, 10) * potential(nae_probability(*point)),
                    sum(map(potential, point)),
                )

    def test_pin_dp_against_exhaustive_restrictions(self):
        for depth in range(3):
            self.assertEqual(pin_extrema(depth), exhaustive_extrema(depth))

    def test_bias_and_pin_bounds_through_depth_five(self):
        marginal = Fraction(1, 2)
        scale = Fraction(21, 10)
        for depth in range(6):
            with self.subTest(depth=depth):
                probabilities = pin_extrema(depth)
                self.assertEqual(probabilities[0], (marginal, marginal))
                self.assertEqual(probabilities[-1], (Fraction(0), Fraction(1)))
                for pins, (lo, hi) in enumerate(probabilities):
                    self.assertLessEqual(lo, marginal)
                    self.assertGreaterEqual(hi, marginal)
                    # Each pinned leaf has V ≤ 7/5; a fair leaf has V = 7/20.
                    envelope = (
                        pins * Fraction(7, 5) + (3**depth - pins) * potential(Fraction(1, 2))
                    ) / scale**depth
                    self.assertLessEqual(max(potential(lo), potential(hi)), envelope)
                marginal = 3 * marginal * (1 - marginal)

    def test_fixed_point_and_biased_recurrences(self):
        for base in (Fraction(1, 3), Fraction(2, 3), Fraction(3, 4)):
            marginal = base
            for depth in range(4):
                self.assertEqual(pin_extrema(depth, base)[0], (marginal, marginal))
                marginal = 3 * marginal * (1 - marginal)


if __name__ == "__main__":
    unittest.main()
