"""Reproduce the finite cover and linear-decoder checks with unittest."""
from collections import Counter
from itertools import combinations, product
from unittest import TestCase

from overlap_gadget import CliqueCover, assignment_masks, clique_free_masks
from overlap_gadget import decode, linear_decoder, toeplitz


class CoverChecks(TestCase):
    def test_every_nonzero_difference_is_uniform(self):
        for d, r in ((2, 4), (5, 2)):
            for z in range(1, 1 << d):
                counts = Counter(toeplitz(z, d, r, s) for s in range(1 << (d+r-1)))
                self.assertEqual(counts, {color: 1 << (d-1) for color in range(1 << r)})

    def test_triangle_free_mask_enumeration(self):
        # Compare the generator with an independent triangle lookup on 3 pairs.
        yielded = list(clique_free_masks(3, 2))
        expected = set()
        for mask in range(4096):
            types = {(pair, a, b) for pair, a, b in product(range(3), range(2), range(2))
                     if mask & (1 << (4*pair + 2*a + b))}
            if not any((0,a,b) in types and (1,a,c) in types and (2,b,c) in types
                       for a,b,c in product(range(2), repeat=3)):
                expected.add(mask)
        self.assertEqual(set(yielded), expected)
        self.assertEqual(len(yielded), len(expected))

    def test_all_constraints_of_bipartite_yes(self):
        cover = CliqueCover([0, 1], [(1, 0)], 1)
        constraints = list(cover.constraints())
        self.assertEqual(len(constraints), cover.seed_count)
        self.assertTrue(all(cover.covers(0, item) for item in constraints))

    def test_missing_constraint_on_injective_projection(self):
        # The two part-0 endpoints are distinct. No triangle can use both.
        cover = CliqueCover([0, 0, 1, 2], [(2, 0), (1, 3), (2, 3)], 3)
        good = 0
        for seed in range(cover.seed_count):
            colors = [toeplitz(v, cover.input_bits, cover.output_bits, seed) for v in range(4)]
            if len(set(colors)) != len(colors):
                continue
            good += 1
            mask = sum(1 << cover.edge_type(i, seed) for i in range(3))
            self.assertTrue(all(not cover.covers(i, (seed, mask)) for i in range(3)))
            # A projected clique supported by these rows would give part 0
            # the same color at both incident positions.
            self.assertNotEqual(colors[0], colors[1])
        self.assertGreaterEqual(8 * good, 7 * cover.seed_count)

    def test_selected_clique_covers_every_clique_free_mask(self):
        allowed = tuple(clique_free_masks(3, 2))
        for clique in assignment_masks(3, 2):
            self.assertTrue(all(clique & mask != clique for mask in allowed))


class DecoderChecks(TestCase):
    def test_uniform_on_every_small_restriction(self):
        for r, b in ((1, 0), (2, 1), (2, 2), (3, 1)):
            width, masks = linear_decoder(r, b)
            self.assertEqual(width, 8*(r+b))
            self.assertEqual(len(masks), r)
            # Unused high coordinates factor out under every restriction.
            used = max(masks).bit_length()
            words = range(1 << used)
            for count in range(b + 1):
                for pins in combinations(range(used), count):
                    buckets = Counter((tuple((x >> j) & 1 for j in pins), decode(x, masks))
                                      for x in words)
                    self.assertEqual(len(buckets), 1 << (count+r))
                    self.assertEqual(set(buckets.values()), {1 << (used-count-r)})
