from fractions import Fraction
from itertools import combinations
from math import comb
import random
import unittest

from block_multihit import (address_edges, address_oracle, decode_nae_rails, greedy_cover,
                            multihit, nae_block, nae_padded_oracle, nae_plan_from_width,
                            nae_product, prepare_nae, product_edges)
from orbit_learner import Tree
from fourier_value import exact_walsh


class BlockMultihitTests(unittest.TestCase):
    def test_exact_address_extremizer(self):
        N = 4
        n = N + 2
        f = address_oracle(N)
        coefficients = exact_walsh(1-2*f(x) for x in range(1 << n))
        support = [i for i,c in enumerate(coefficients) if c]
        self.assertEqual(len(support), N*N)
        for address in range(N):
            for phase in range(N):
                mask = (1 << address) | (phase << N)
                self.assertEqual(coefficients[mask],
                                 Fraction((-1)**((address & phase).bit_count()), N))
        for t in range(N):
            edges = list(address_edges(N, t))
            for edge in edges:
                self.assertEqual(sum(c*c for i,c in enumerate(coefficients) if not i & edge),
                                 Fraction(t, N))
            for family in combinations(support, t):
                self.assertTrue(any(all(not e & f for f in family) for e in edges))
            union, chosen = multihit(f, n, edges, 2*N, 1)
            self.assertEqual(len(chosen), t+1)
            self.assertTrue(all(union & e for e in edges))
            self.assertEqual((union & ((1 << N)-1)).bit_count(), t+1)

    def test_positive_case_without_unknown_weight(self):
        # For w=2 I[x_2=0], both singleton coordinate fibers are balanced
        # under the weighted law. The two-bit parity comparator is exact.
        f = lambda x: (x & 3).bit_count() % 2
        edges = [1, 2]
        for e in edges:
            for z in range(8):
                self.assertEqual(sum(2*int(not x & 4)*(1-2*f(x))
                                     for x in range(8) if (x ^ z) & ~e == 0), 0)
        self.assertEqual(multihit(f, 3, edges, 4, 1), (3, (3,)))

    def test_greedy_ties_stalling_and_empty_family(self):
        self.assertEqual(greedy_cover([2, 1], [1, 2]), (3, (1, 2)))
        self.assertIsNone(greedy_cover([1, 2], [1, 4]))
        self.assertIsNone(multihit(lambda x: 0, 2, [0], 1, 1))
        self.assertEqual(multihit(lambda x: 0, 4, [], 1, 1), (0, ()))

    def test_sampled_list(self):
        # Empty-axis constant target has no hitting frequency for edge {0}.
        self.assertIsNone(multihit(lambda x: 0, 1, [1], 1, 1,
                                   rng=random.Random(3), enumerate_small=False))

    def test_nae_plan(self):
        p = prepare_nae(5, 2, Fraction(2, 5))
        self.assertEqual((p.B, p.W, p.k, p.L), (74, 6, 0, 6))
        p = nae_plan_from_width(1 << 32)
        self.assertEqual((p.k, p.n0, p.D, p.C0, p.C1, p.Q, p.t),
                         (3, 27, 8, 15, 11, 10, 1))
        self.assertEqual(p.L, (1 << 32)//27)
        self.assertEqual(nae_plan_from_width((1 << 32)-1).k, 2)
        self.assertEqual(nae_plan_from_width(1 << 64).t, 1)
        self.assertEqual(nae_plan_from_width(1 << 256).t, 2)

    def test_nine_bit_core(self):
        p = nae_plan_from_width(1 << 16)
        self.assertEqual((p.n0, p.C0, p.C1, p.D, p.Q, p.t), (9, 6, 5, 4, 4, 1))
        labels = [nae_block(p.k, z) for z in range(512)]
        coefficients = exact_walsh(1-2*v for v in labels)
        support = [i for i,c in enumerate(coefficients) if c]
        self.assertEqual(max(i.bit_count() for i in support), p.D)
        edges = list(product_edges(9, p.Q, 1))
        self.assertEqual(len(set(edges)), comb(9, 4))
        for mask in support:
            self.assertTrue(any(not mask & edge for edge in edges))
        # For every mask and every partial assignment, record both possible labels.
        # Confirm the first possible certificate sizes for labels 0 and 1.
        for count, expected in [(4, set()), (5, {1}), (6, {0,1})]:
            certified = set()
            for edge in product_edges(9, count, 1):
                fixed = 511 ^ edge
                outcomes = {}
                for z, label in enumerate(labels):
                    key = z & fixed
                    outcomes[key] = outcomes.get(key, 0) | (1 << label)
                self.assertEqual(len(outcomes), 1 << count)
                certified.update(v-1 for v in outcomes.values() if v in (1,2))
            self.assertEqual(certified, expected)

    def test_product_edges_and_restriction(self):
        edges = list(product_edges(3, 1, 2))
        self.assertEqual(len(set(edges)), 9)
        self.assertTrue(all((e & 7).bit_count() == (e >> 3).bit_count() == 2 for e in edges))
        self.assertEqual(list(product_edges(3, 0, 2)), [63])
        f = nae_padded_oracle(lambda x: x & 1, 1, 1, 2)
        labels = [f(x) for x in range(128)]
        def build(bit, word):
            if bit < 0:
                return Tree(label=labels[word])
            return Tree(bit=bit, zero=build(bit-1, word),
                        one=build(bit-1, word | (1 << bit)))
        tree = build(6, 0)
        for rails in range(64):
            a, b = rails & 7, rails >> 3
            self.assertEqual(nae_product(1, 2, rails),
                             int(a not in (0,7)) ^ int(b not in (0,7)))
            class FixedDraw:
                def getrandbits(self, count):
                    assert count == 6
                    return rails
            decoded = decode_nae_rails(tree, 1, 1, 2, rng=FixedDraw())
            self.assertEqual([decoded(0), decoded(1)], [0,1])
