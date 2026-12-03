from fractions import Fraction
from itertools import combinations
import random
import unittest
from unittest.mock import patch

from orbit_learner import Tree
from restriction_compiler import RestrictionCompiler
from two_party_probes import (AddressedIP, _missing_half_projections, find_anchor,
                              learn_restriction_gadget, learn_via_addressed_ip,
                              synthesize_three_probes, three_probes)


class TwoPartyProbeTests(unittest.TestCase):
    def test_high_precision_fallback_and_reduction_scale(self):
        from two_party_probes import _truth_tree, reduction_gadget
        from unittest.mock import patch
        oracle = lambda x: (x & 3) == 2
        tree = _truth_tree(oracle, 4)
        self.assertTrue(all(tree(x) == oracle(x) for x in range(16)))
        with patch("two_party_probes._truth_tree", return_value=tree) as brute:
            self.assertIs(learn_restriction_gadget(oracle, 8, epsilon=Fraction(1, 1<<66)), tree)
            brute.assert_called_once_with(oracle, 93)
        g = reduction_gadget(7, 5, Fraction(1, 4))
        self.assertGreaterEqual(g.N//8, 7 + 2*(g.N.bit_length()-1) + 1)
        self.assertGreaterEqual(g.k, 32)

    def test_small_anchor_and_exact_error(self):
        # Synthetic equality table supports a complete cube check.
        d = 4
        rows = [0, 5, 10, 5]
        anchor = _missing_half_projections(iter(rows), d, 4)
        self.assertEqual(anchor, 15)
        def oracle(w):
            data, selectors = w & 15, w >> d
            mode, address = divmod(selectors, 4)
            return selectors.bit_count() % 2 ^ (
                (data & (3 << (address % 3))).bit_count() % 2 if mode else
                int(data == rows[address]))
        errors = sum(oracle(w) != three_probes(oracle, w, d, anchor)
                     for w in range(1 << (d+3)))
        self.assertEqual(Fraction(errors, 1 << (d+3)), Fraction(1, 2 << d))

    def test_synthesis_with_permuted_known_selectors(self):
        # Data bits are 0,2,3,5. Selector bit 1 switches mode and selector
        # bit 4 swaps between two signed affine branches.
        rows = (0, 5)
        def oracle(point):
            data = sum((point >> i & 1) << j for j,i in enumerate((0,2,3,5)))
            mode, address = point >> 1 & 1, point >> 4 & 1
            return (mode ^ address ^ (int(data == rows[address]) if not mode else
                                      (data & (3 << address)).bit_count() % 2))
        anchor = (1 << 2) | (1 << 5)
        calls = []
        def counted(w):
            calls.append(w)
            return oracle(w)
        h = synthesize_three_probes(counted, 6, [4, 1], 2, anchor)
        self.assertEqual(len(calls), 4*3*5)
        mistakes = sum(h(w) != oracle(w) for w in range(64))
        self.assertEqual(mistakes, 2)
        self.assertLessEqual(h.leaves(), 16)

    def test_sampled_selector_front_end_with_synthetic_sign_mask(self):
        # q=8 needs 2^29 address/mode cases. Intercept synthesis and test
        # the sampled identification and random anchor interface separately.
        actual = list(range(0, 58, 2))
        selector_mask = sum(1 << i for i in actual)
        oracle = lambda w: (w & selector_mask).bit_count() % 2
        with patch("two_party_probes.synthesize_three_probes", return_value=Tree()) as build:
            learn_restriction_gadget(oracle, 8, rng=random.Random(9))
            _, n, recovered, q, anchor = build.call_args.args
        self.assertEqual((n, recovered, q), (93, actual, 8))
        self.assertEqual(anchor & selector_mask, 0)

    def test_compiler_anchor(self):
        gadget = RestrictionCompiler(2, 3, 0x43, 2)
        anchor = find_anchor(gadget)
        self.assertEqual(anchor, 258)
        for address in range(1 << (2*gadget.M)):
            row = gadget.row(address)
            self.assertNotEqual(row & 255, anchor & 255)
            self.assertNotEqual(row >> 8, anchor >> 8)
        # Check both modes including the exceptional equality input.
        for address in (0, 3, 63, 728, 4095):
            for mode in (0, 1):
                selectors = address | (mode << (2*gadget.M))
                for data in (0, 256, 0xffff, gadget.row(address)):
                    point = data | (selectors << gadget.d)
                    expected = selectors.bit_count() % 2
                    expected ^= mode * ((data & gadget.line(address)).bit_count() % 2)
                    self.assertEqual(three_probes(gadget, point, gadget.d, anchor), expected)
        with self.assertRaises(ValueError):
            find_anchor(gadget, max_rows=16)

    def test_crossings_for_every_cut_and_disjoint_edges(self):
        gadget = AddressedIP(8, 3, 0b1011)
        matchings = [gadget.edges(a) for a in range(64)]
        for edges in matchings:
            self.assertEqual(len({bit for edge in edges for bit in edge}), 6)
        for cut in range(1 << 8):
            size = cut.bit_count()
            def crossing(edge):
                i, j = edge
                return (cut >> i ^ cut >> j) & 1
            total = sum(crossing(edge) for edges in matchings for edge in edges)
            # Every a != 0 gives uniform distinct ordered endpoints in total.
            extra = sum(crossing(e) for edges in matchings[:8] for e in edges)
            self.assertEqual(total, 2 * gadget.k * size * (8-size) + extra)
            if 3 <= size <= 5:
                self.assertGreaterEqual(Fraction(total, 64), Fraction(4*gadget.k, 9))

    def test_walsh_orthogonality(self):
        gadget = AddressedIP(4, 2, 0b111)
        for address in range(16):
            edges = gadget.edges(address)
            for left_bits in combinations(range(4), 2):
                right_bits = tuple(i for i in range(4) if i not in left_bits)
                active = {i for e in edges if len(set(e) & set(left_bits)) == 1
                          for i in e if i in left_bits}
                rows = {}
                for x in range(4):
                    low = sum((x >> k & 1) << i for k,i in enumerate(left_bits))
                    values = []
                    for y in range(4):
                        high = sum((y >> k & 1) << i for k,i in enumerate(right_bits))
                        values.append(1 - 2*gadget((address << 4) | low | high))
                    rows[low] = values
                for x in rows:
                    for z in rows:
                        distinct = any((x >> i ^ z >> i) & 1 for i in active)
                        dot = sum(a*b for a,b in zip(rows[x], rows[z]))
                        self.assertEqual(abs(dot), 0 if distinct else 4)

    def test_mux_learning_interface(self):
        gadget = AddressedIP(2, 1, 3)
        calls = []
        def exact(oracle, width, leaves, epsilon):
            calls.append((width, leaves, epsilon))
            def build(bit, point):
                if bit == width:
                    return Tree(label=oracle(point))
                return Tree(bit=bit, zero=build(bit+1, point),
                            one=build(bit+1, point | (1 << bit)))
            return build(0, 0)
        tree = learn_via_addressed_ip(lambda x: x, 1, 2, Fraction(1, 8),
                                      gadget, exact, rng=random.Random(12))
        self.assertEqual([tree(0), tree(1)], [0, 1])
        self.assertEqual(calls, [(6, 18, Fraction(1, 256))]*4)
