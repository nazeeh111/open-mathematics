from fractions import Fraction
import random
import unittest

from degree_backdoor import (_affine, corrected_degree_oracle, derivative, learn_close_degree_backdoor,
                             find_degree_backdoor, learn_degree_backdoor, localize)


class DegreeBackdoorTests(unittest.TestCase):
    def test_sparse_direction_localization_and_shift(self):
        dirs = (1 | 1 << 9, 1 << 2 | 1 << 7, 1 << 3 | 1 << 11)
        f = lambda x: int(bool(x >> 9 & 1) and bool(x >> 7 & 1) and bool(x >> 11 & 1))
        base, axes = localize(f, 0, dirs)
        self.assertEqual(axes, (1 << 9, 1 << 7, 1 << 11))
        self.assertEqual(base, 1 | 1 << 2 | 1 << 3)
        self.assertEqual(derivative(f, base, axes), 1)
        with self.assertRaises(ValueError):
            localize(f, 0, (1, 1))

    def test_hidden_switch_and_affine_parity_fibers(self):
        # The hidden selector is bit 3. Its restrictions are two different parities.
        def mux(x):
            return ((x >> 1) ^ (x >> (2 if x & 8 else 0))) & 1
        for exact in (True, False):
            tree = learn_degree_backdoor(mux, 4, 8, 1, 1, Fraction(1, 8),
                                         rng=random.Random(57), exact_small=exact)
            self.assertEqual([tree(x) for x in range(16)], [mux(x) for x in range(16)])
        self.assertEqual(_affine(lambda x: x.bit_count() % 2, 7, 0, 8).leaves(), 8)
        self.assertEqual(_affine(lambda x: x.bit_count() % 2, 7, 0, 4).leaves(), 1)

    def test_quadratic_residuals_and_unknown_selector(self):
        def target(x):
            if x >> 5 & 1:
                return ((x >> 3) & (x >> 2) & 1) ^ (x >> 1 & 1)
            return (x >> 4 & 1) ^ ((x >> 1) & x & 1)
        tree = learn_degree_backdoor(target, 6, 12, 1, 2, Fraction(1, 5),
                                     rng=random.Random(19))
        self.assertTrue(all(tree(x) == target(x) for x in range(64)))

    def test_constant_piece_and_degree_zero(self):
        tree = learn_degree_backdoor(lambda x: 1, 8, 1, 0, 2, 1, rng=random.Random(1))
        self.assertEqual(tree.leaves(), 1)
        parity = lambda x: (x & 5).bit_count() % 2
        tree = learn_degree_backdoor(parity, 4, 4, 2, 0, Fraction(1, 2))
        self.assertTrue(all(tree(x) == parity(x) for x in range(16)))

    def test_macro_rounds_stop_off_promise(self):
        # A knowingly too-small leaf bound forces the explicit two-round cap.
        def large_quadratic(x):
            return ((x & (x >> 1) & 0x55555).bit_count() % 2)
        tree = learn_degree_backdoor(large_quadratic, 20, 1, 0, 2, 1,
                                     rng=random.Random(4))
        self.assertEqual(tree.leaves(), 16)

    def test_local_correction_at_corrupted_point(self):
        calls = []
        def clean(x):
            return ((x >> 4) ^ (x & (x >> 1))) & 1
        def noisy(x):
            calls.append(x)
            return clean(x) ^ int(x == 7)
        correct = corrected_degree_oracle(noisy, 5, 2, .01, rng=random.Random(43))
        self.assertEqual([correct(x) for x in range(32)], [clean(x) for x in range(32)])
        count = len(calls)
        self.assertEqual(correct(7), clean(7))
        self.assertEqual(len(calls), count)

    def test_robust_parity_above_affine_leaf_cap(self):
        # Flipping one point permits one pair of sibling leaves to merge.
        # The noisy f has a 31-leaf tree; its clean parity requires 32 leaves.
        def f(x):
            return (x.bit_count() & 1) ^ int(x == 7)
        tree = learn_close_degree_backdoor(f, 5, 31, 0, 1, Fraction(1, 4),
                                          Fraction(1, 32), rng=random.Random(11))
        self.assertTrue(all(tree(x) == x.bit_count() % 2 for x in range(32)))
        self.assertEqual(sum(tree(x) != f(x) for x in range(32)), 1)

    def test_robust_clean_smoke_and_noise_limit(self):
        f = lambda x: (x & (x >> 1)) & 1
        tree = learn_close_degree_backdoor(f, 2, 3, 1, 1, Fraction(1, 4),
                                           0, rng=random.Random(10))
        self.assertTrue(all(tree(x) == f(x) for x in range(4)))
        with self.assertRaises(ValueError):
            learn_close_degree_backdoor(f, 2, 3, 1, 1, Fraction(1, 4), Fraction(1, 8))


    def test_dfs_finds_a_real_budget_one_backdoor(self):
        # Only the high hub bit meets every quadratic monomial. The first
        # exact witness also contains low bit 0, giving a dead branch to try.
        def hub(x):
            return (x >> 3 & 1) * ((x & 7).bit_count() % 2)
        answer = find_degree_backdoor(hub, 4, 1, 1, 1e-8)
        self.assertEqual(answer, 8)
        for base in range(16):
            for a, b in [(1,2), (1,4), (2,4)]:
                self.assertEqual(derivative(hub, base, (a,b)), 0)
        # Disjoint quadratic terms cannot both be killed by one pin.
        two_pairs = lambda x: ((x & (x >> 1) & 5).bit_count() % 2)
        self.assertIsNone(find_degree_backdoor(two_pairs, 4, 1, 1, 1e-8))
        answer = find_degree_backdoor(two_pairs, 4, 2, 1, 1e-8)
        self.assertEqual(answer.bit_count(), 2)
        self.assertTrue(answer & 3 and answer & 12)
