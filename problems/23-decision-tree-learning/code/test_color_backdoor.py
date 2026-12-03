from fractions import Fraction
from itertools import product
import random
import unittest

from color_backdoor import (_buckets, _candidates, _correct_cell, _draw_trial,
                            _fit, learn_color_backdoor)
from degree_backdoor import derivative


class ColorBackdoorTests(unittest.TestCase):
    def test_accuracy_grid_without_noise_promise(self):
        from color_backdoor import learn_color_adaptive
        oracle = lambda x: (x & 3).bit_count() % 2
        tree = learn_color_adaptive(oracle, 3, 4, 0, 0.5, rng=random.Random(983))
        self.assertEqual([tree(x) for x in range(8)], [oracle(x) for x in range(8)])

    def test_injective_colorings(self):
        class Colors:
            def __init__(self, sequence):
                self.sequence = iter(sequence)
            def randrange(self, m):
                return next(self.sequence)
        good = 0
        for coloring in product(range(3), repeat=3):
            buckets = _buckets(3, 3, Colors(coloring))
            good += all(mask.bit_count() == 1 for mask in buckets)
        self.assertEqual(good, 6)

    def test_two_directions_in_same_bin(self):
        class Draw:
            values = iter((4, 1, 2))
            def randrange(self, m):
                return 0
            def getrandbits(self, n):
                return next(self.values)
        base, directions, free = _draw_trial(3, (7,), 4, Draw())
        self.assertEqual((base, directions, free), (4, (1,2), 3))
        self.assertEqual(derivative(lambda x: int(x & 3 == 3), base, directions), 1)

    def test_masked_cell_correction(self):
        free, fixed = 126, 129
        seen = []
        def clean(x):
            return (x ^ ((x >> 1) & (x >> 4))) & 1
        def noisy(x):
            seen.append(x)
            return clean(x) ^ int(x == 135)
        correct = _correct_cell(noisy, 8, fixed, free, 1/16, random.Random(9))
        for x in (135, 129, 255, 147):
            self.assertEqual(correct(x), clean(x))
        self.assertTrue(all(x & ~free == fixed for x in seen))

    def test_parity_fits_and_cap(self):
        def clean(x):
            return (x & (14 if x & 1 else 18)).bit_count() % 2 ^ int(x & 1)
        noisy = lambda x: clean(x) ^ int(x == 9)
        tree = _fit(noisy, 6, 1, 8, 64, random.Random(3))
        self.assertTrue(all(clean(x) == tree(x) for x in range(64)))
        wide = _fit(lambda x: x.bit_count() % 2, 8, 0, 1, 256, random.Random(3))
        self.assertEqual(wide.leaves(), 1)

    def test_single_small_budget_path(self):
        f = lambda x: int(x & 3 == 3)
        trees = list(_candidates(f, 3, 3, 1, 1, 100, 8, random.Random(7)))
        self.assertEqual(len(trees), 2)
        self.assertTrue(all(trees[-1](x) == f(x) for x in range(8)))

    def test_public_sampled_no_backdoor(self):
        f = lambda x: 1 ^ ((x & 0x4011).bit_count() % 2)
        tree = learn_color_backdoor(f, 15, 8, 0, Fraction(1, 4), 0, rng=random.Random(4))
        self.assertEqual(tree.leaves(), 8)
        self.assertTrue(all(tree(x) == f(x) for x in range(1 << 15)))
        with self.assertRaises(ValueError):
            learn_color_backdoor(f, 15, 8, 1, Fraction(1, 4), Fraction(1, 64))

    def test_public_one_hidden_coordinate(self):
        f = lambda x: int((x & 3) == 3)
        tree = learn_color_backdoor(f, 3, 3, 1, Fraction(1, 4), 0, rng=random.Random(13))
        self.assertTrue(all(tree(x) == f(x) for x in range(8)))
