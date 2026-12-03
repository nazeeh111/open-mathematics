from collections import defaultdict
from fractions import Fraction
import random
import unittest

from block_balance import (bent_pad, decode_random_rails, hitting_frequency,
                           padded_oracle, transversal_edges)
from fourier_value import exact_walsh
from orbit_learner import Tree


class BlockBalanceTests(unittest.TestCase):
    def test_dual_rail_spectrum_and_hits(self):
        for r in (1, 2):
            size = 1 << (4*r)
            labels = [1 - 2*bent_pad(z, r) for z in range(size)]
            spectrum = exact_walsh(labels)
            edges = list(transversal_edges(r))
            self.assertEqual(len(set(edges)), 4**r)
            expected = {}
            for u in range(4**r):
                support = u | ((u ^ (4**r-1)) << (2*r))
                phase = (u & (u >> r) & ((1 << r)-1)).bit_count() % 2
                expected[support] = Fraction(1 - 2*phase, 1 << r)
                self.assertEqual(sum(not (support & e) for e in edges), 1)
            self.assertEqual({i:c for i,c in enumerate(spectrum) if c}, expected)
            for fixed in edges:
                sums = defaultdict(int)
                for z, sign in enumerate(labels):
                    sums[z & fixed] += sign
                self.assertEqual(len(sums), 4**r)
                self.assertTrue(all(abs(Fraction(v, 4**r)) == Fraction(1, 1 << r)
                                    for v in sums.values()))

    def test_signed_reciprocal(self):
        from block_balance import reciprocal_balance_value
        for penalty in (0, 1, 7):
            result = reciprocal_balance_value(lambda x: bent_pad(x, 1), 4,
                     transversal_edges(1), 16, penalty, Fraction(1, 4))
            self.assertEqual(result, Fraction(1, 1+penalty))
        # With a constant target each of the two edges is missed.
        result = reciprocal_balance_value(lambda x: 0, 1, [1, 1], 1, 3,
                 Fraction(3, 4), rng=random.Random(51), enumerate_small=False)
        self.assertEqual(result, Fraction(1, 7))

    def test_unknown_weight_hitting_witness(self):
        # Only the verifier knows w=2 times the indicator of x_2=0.
        # Under this density x_0,x_1 remain independent and fair.
        f = lambda x: (x & 3).bit_count() % 2
        weights = [2*int(not x & 4) for x in range(8)]
        self.assertEqual(sum(v*v for v in weights)/8, 2)
        for edge in [1, 2]:
            for outside in range(8):
                self.assertEqual(sum(weights[x]*(1-2*f(x)) for x in range(8)
                                     if (x ^ outside) & ~edge == 0), 0)
        self.assertEqual(hitting_frequency(f, 3, [1, 2], 4, 1, 2), 3)

    def test_sampled_km_and_deterministic_filter(self):
        # The sampled path must retain frequency zero for a constant tree.
        mask = hitting_frequency(lambda x: 0, 1, [], 1, 1, 1,
                                 rng=random.Random(5), enumerate_small=False)
        self.assertEqual(mask, 0)
        # Full parity hits every singleton but exceeds the nine-bit width cap.
        self.assertIsNone(hitting_frequency(lambda x: x.bit_count() % 2, 10,
                                            [1 << i for i in range(10)], 2, 1, 1))
        self.assertIsNone(hitting_frequency(lambda x: 0, 2, [1], 1, 1, 1))

    def test_decoder_with_arbitrary_rail_draws(self):
        r, n = 1, 1
        f = padded_oracle(lambda x: x & 1, n, r)
        def build(bit, point):
            if bit < 0:
                return Tree(label=f(point))
            return Tree(bit=bit, zero=build(bit-1, point),
                        one=build(bit-1, point | (1 << bit)))
        tree = build(n+4*r-1, 0)
        class Fixed:
            def __init__(self, value):
                self.value = value
            def getrandbits(self, count):
                assert count == 4*r
                return self.value
        for rails in range(1 << (4*r)):
            h = decode_random_rails(tree, n, r, rng=Fixed(rails))
            self.assertEqual([h(0), h(1)], [0, 1])
