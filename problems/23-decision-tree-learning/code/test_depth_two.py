"""Tests for the near-critical chain learner and guarding arithmetic."""

from fractions import Fraction
import math
import random
import unittest

from depth_two import _chain, _points, decode_guards, guard_count, guarded_oracle, learn_near_two
from orbit_learner import Tree


class DepthTwoTests(unittest.TestCase):
    def test_subcube_enumeration_and_sampling(self):
        rng = random.Random(231)
        self.assertEqual(set(_points(4, 0b1010, 1, 4, rng)), {1, 3, 9, 11})
        self.assertEqual(len(list(_points(4, 0b1010, 1, 2, rng))), 2)
        for x in _points(32, (1 << 30) - 1, 1 << 31, 20, rng):
            self.assertEqual(x >> 30, 2)

    def test_every_two_variable_function(self):
        for table in range(16):
            def oracle(x):
                return (table >> x) & 1
            tree = learn_near_two(oracle, 2, Fraction(1, 8))
            self.assertTrue(all(tree(x) == oracle(x) for x in range(4)))

    def test_root_splits_and_deferred_fork(self):
        # A depth-two fork with unrelated tests in its two branches.
        mux = lambda x: (x >> (1 if x & 1 else 2)) & 1
        # A spine with a deferred fork replacing its last exit.
        tail = lambda x: mux(x >> 3) if x & 7 == 7 else int(x & 3 == 1)
        for n, oracle in [(3, mux), (6, tail)]:
            tree = learn_near_two(oracle, n, Fraction(1, 8))
            self.assertTrue(all(tree(x) == oracle(x) for x in range(1 << n)))

    def test_sampled_literal_fit(self):
        # Every first-step halfcube has 128 points and a budget of only 16.
        calls = []
        def oracle(x):
            calls.append(x)
            return (x >> 4) & 1
        tree = _chain(oracle, 8, 255, 0, 1, 16, random.Random(17))
        self.assertEqual(len(calls), 2 * 8 * 16)
        self.assertEqual(tree.bit, 4)
        self.assertEqual(tree.zero.label, 0)

    def test_singleton_cube(self):
        self.assertEqual(learn_near_two(lambda x: 1, 0, 1)(0), 1)

    def test_guard_bounds(self):
        for n in [1, 2, 17, 1024]:
            for exponent in [1, 2, 5]:
                m = guard_count(n, exponent)
                p = Fraction(1, 1 << m)
                self.assertLessEqual(2 * (1 - p) + n * p,
                                     2 + Fraction(1, (n + m)**exponent))

    def test_guard_decoder_and_error_transfer(self):
        n, m = 2, 3
        payload = lambda x: x.bit_count() % 2
        oracle = guarded_oracle(payload, n, m)
        leaf0, leaf1 = Tree(), Tree(label=1)
        h = Tree(bit=0, zero=Tree(bit=2, zero=leaf1, one=leaf0),
                 one=Tree(bit=4, zero=leaf0, one=leaf1))
        decoded = decode_guards(h, n)
        prefix = ((1 << m) - 1) << n
        for x in range(1 << n):
            self.assertEqual(decoded(x), h(prefix | x))
            self.assertEqual(payload(x), oracle(prefix | x))
        active_mistakes = sum(decoded(x) != payload(x) for x in range(1 << n))
        cube_mistakes = sum(h(x) != oracle(x) for x in range(1 << (n + m)))
        self.assertLessEqual(active_mistakes, cube_mistakes)

    def test_guarded_majority_influence(self):
        # Resampling flips a pivotal payload bit with probability one half.
        # The guard activation probability cancels in the comparison.
        n = 65535
        pivotal_times_half = Fraction(math.comb(n - 1, n // 2), 1 << n)
        self.assertLess(pivotal_times_half, Fraction(1, 102))
        p = Fraction(1, 1 << 16)
        self.assertLessEqual(2 * (1-p) + n*p, 3)
        self.assertLess(p * pivotal_times_half, 2 * (p/4) / (17*3))
        # Direct finite-cube check of the same resampling formula.
        small, m = 5, 3
        f = guarded_oracle(lambda x: int(x.bit_count() > small // 2), small, m)
        flips = sum(f(x) != f(x ^ 1) for x in range(1 << (small + m)))
        self.assertEqual(Fraction(flips, 2 << (small + m)),
                         Fraction(math.comb(small - 1, small // 2), 1 << (small + m)))
        guard_flips = sum(f(x) != f(x ^ (1 << small))
                          for x in range(1 << (small + m)))
        self.assertEqual(Fraction(guard_flips, 2 << (small + m)), Fraction(1, 2 << m))


if __name__ == '__main__':
    unittest.main()
