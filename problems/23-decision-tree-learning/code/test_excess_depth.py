from fractions import Fraction
import random
import unittest

from excess_depth import _estimate, _fit_residual, _peel, learn_excess_depth


class ExcessDepthTests(unittest.TestCase):
    def test_exhaustive_and_sampled_estimates(self):
        calls = []
        def label(x):
            calls.append(x)
            return x & 1
        rng = random.Random(1)
        self.assertEqual(_estimate(3, 3, 4, label, Fraction(1, 10), .1, rng),
                         Fraction(1, 2))
        self.assertEqual(set(calls), {4, 5, 6, 7})
        calls.clear()
        _estimate(20, (1 << 19)-1, 1 << 19, label, Fraction(1, 4), .1, rng)
        self.assertEqual(len(calls), 24)
        self.assertTrue(all(x >> 19 == 1 for x in calls))

    def test_fitting_residual_with_pinned_coordinate(self):
        parity = lambda x: (x & 0b1101).bit_count() % 2
        tree = _fit_residual(parity, 4, 0b1110, 1, Fraction(1, 8),
                             Fraction(2), .1, random.Random(2))
        self.assertEqual(tree.leaves(), 4)
        self.assertTrue(all(tree(x) == parity(x) for x in range(1, 16, 2)))

    def test_blocked_prefix_then_three_bit_residual(self):
        # The first two bits are pure exits. After pinning them one, every
        # remaining signed literal has a balanced parity residual.
        f = lambda x: int((x & 3) == 3) * ((x >> 2).bit_count() % 2)
        tree = _peel(f, 5, Fraction(1, 8), Fraction(1, 4), .1, random.Random(4))
        self.assertTrue(all(tree(x) == f(x) for x in range(32)))
        self.assertEqual(tree.leaves(), 10)

    def test_public_interface_and_validation(self):
        for n, eps, eta, f in [
                (0, 1, 0, lambda x: 1),
                (3, Fraction(1, 4), 0, lambda x: (x >> (1 if x & 1 else 2)) & 1),
                (4, Fraction(1, 7), 2, lambda x: x.bit_count() % 2),
                (6, Fraction(1, 2), 0, lambda x: int(x == 63))]:
            tree = learn_excess_depth(f, n, eps, eta, rng=random.Random(3))
            self.assertLessEqual(sum(tree(x) != f(x) for x in range(1 << n)),
                                 eps*(1 << n))

    def test_error_parameters(self):
        for epsilon, eta, failure in [(0, 0, .5), (1, -1, .5), (1, 0, 0)]:
            with self.assertRaises(ValueError):
                learn_excess_depth(lambda x: 0, 2, epsilon, eta, failure)


if __name__ == '__main__':
    unittest.main()
