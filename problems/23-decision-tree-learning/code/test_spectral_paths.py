from fractions import Fraction
from random import Random
import unittest

from spectral_paths import fit_private_literals, learn_spectral_paths, parameters, spectral_records


def hints(target, n, threshold, width):
    cube = range(1 << n)
    return spectral_records(target, n, cube, [(x, target(x)) for x in cube], threshold, width)


class SpectralPathTests(unittest.TestCase):
    def test_nonlinear_routes_and_signed_private_literals(self):
        # Bit 2 is reused in distinct branches. The branch on bit 1 is unbalanced.
        def cell(x):
            if x & 1:
                return (3, 5) if x & 4 else (4, 5)
            if x & 2:
                return (5, 3)
            return (6, 7) if x & 4 else (7, 7)

        def target(x):
            j, _ = cell(x)
            return ((x >> j) & 1) ^ (j % 2)

        examples = [(x, target(x)) for x in range(256)]
        sample_tree = fit_private_literals(examples, 8, Fraction(1, 8))
        self.assertTrue(all(sample_tree(x) == y for x, y in examples))
        rows = hints(target, 8, Fraction(1, 8), 4)
        self.assertEqual(len(rows), 256)
        for x, label, hint in rows:
            j, path = cell(x)
            self.assertEqual((label, hint), (target(x), path | (1 << j)))
        tree = learn_spectral_paths(target, 8, 10, 0.25, 0.1, 0, rng=Random(1))
        self.assertTrue(all(tree(x) == target(x) for x in range(256)))

    def test_equal_mass_adjacent_nested_parities(self):
        def target(x):
            tag = 6 if x & 1 else 2
            return (x & tag).bit_count() % 2

        rows = hints(target, 3, Fraction(1, 2), 3)
        self.assertEqual(len(rows), 8)
        self.assertTrue(all(hint == 7 for _, _, hint in rows))
        self.assertEqual(hints(target, 3, Fraction(1, 2), 2), [])
        tree = learn_spectral_paths(target, 3, 8, 0.25, 0.1, 1, rng=Random(2))
        self.assertTrue(all(tree(x) == target(x) for x in range(8)))

    def test_deep_leaf_discard_and_unequal_mass_neighbor(self):
        def target(x):
            tag = 4 if not x & 1 else (12 if x & 2 else 8)
            return (x & tag).bit_count() % 2

        rows = hints(target, 4, Fraction(1, 2), 4)
        self.assertEqual({x for x, _, _ in rows}, set(range(0, 16, 2)))
        self.assertTrue(all(hint == 5 for _, _, hint in rows))

    def test_coded_address_gradient_distribution(self):
        # Columns 01, 10 and 11; rowspace 000, 101, 110, 011.
        columns = [1, 2, 3]
        counts = [0] * 8
        for raw in range(8):
            addr = 0
            for i, column in enumerate(columns):
                if raw & (1 << i):
                    addr ^= column
            for memory in range(16):
                value = (memory >> addr) & 1
                mask = sum((value ^ ((memory >> (addr ^ col)) & 1)) << i
                           for i, col in enumerate(columns))
                counts[mask] += 1
        self.assertEqual(counts, [16]*8)
        self.assertEqual(sum(counts[i] for i in (0, 5, 6, 3)), sum(counts)//2)

    def test_empty_tag_and_input_bounds(self):
        tree = learn_spectral_paths(lambda _: 1, 0, 1, 0.5, 0.1, 0, rng=Random(3))
        self.assertEqual(tree(0), 1)
        tau, width, anchors, refs = parameters(100, 4, Fraction(1, 2), Fraction(1, 3), 1)
        self.assertEqual((tau, width), (Fraction(1, 64), 9))
        self.assertGreater(anchors, 0)
        self.assertGreater(refs, 0)
