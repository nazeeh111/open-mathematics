from fractions import Fraction
import random
import unittest

from conflict_hints import conflict_certificate, greedy_cover, shrink_conflict


class ConflictHints(unittest.TestCase):
    def test_weighted_greedy_and_replacement(self):
        self.assertEqual(greedy_cover([3], (1,1,1)), 1)
        self.assertEqual(greedy_cover([3,6], (1,1,1)), 2)
        self.assertEqual(greedy_cover([3,6], (1,3,1)), 5)
        # Cross products compare arbitrary-precision integers without rounding.
        t = 10**50
        self.assertEqual(greedy_cover([3,6], (t,2*t-1,t)), 2)
        self.assertEqual(greedy_cover([3,6], (t,2*t+1,t)), 5)
        with self.assertRaises(ValueError):
            greedy_cover([1], (0,))

    def test_nonmonotone_shrinking(self):
        self.assertEqual(shrink_conflict(lambda x: x in (7,5,4), 0, 0, 7), 4)
        # 7 has an opposite strict subset, but is single-deletion minimal.
        self.assertEqual(shrink_conflict(lambda x: x in (7,1), 0, 0, 7), 7)

    def test_promised_cap_and_sampling(self):
        calls = []
        def label(x):
            calls.append(x)
            return x & 1
        class Ones:
            def getrandbits(self, n):
                return (1 << n)-1
        args = dict(rng=Ones(), exact_small=False)
        self.assertEqual(conflict_certificate(lambda _: 1, 6, 3, 1, .1, .1, **args), 0)
        self.assertEqual(conflict_certificate(label, 6, 0, 2, .1, .1, **args), 1)
        # One witness at this two-leaf bound; no second batch is needed.
        self.assertLessEqual(len(calls), 2+2*6)

    def test_exact_small_conditional_runs(self):
        rng = random.Random(31)
        costs = (2,3,5)
        H = sum(Fraction(1,j) for j in range(1,8))
        for table in range(256):
            def label(x):
                return (table >> x) & 1
            for anchor in range(8):
                hint = conflict_certificate(label, 3, anchor, 8, .1, .05, costs=costs, rng=rng)
                exact = [mask for mask in range(8)
                         if all(label(x)==label(anchor) for x in range(8)
                                if (x^anchor)&mask == 0)]
                def price(mask):
                    return sum(costs[i] for i in range(3) if mask >> i & 1)
                self.assertIn(hint, exact)
                self.assertLessEqual(price(hint), H*min(map(price,exact)))

    def test_tribes(self):
        groups = (7, 56, 448)
        costs = (3,1,2, 1,4,2, 2,3,1)
        def label(x):
            return int(any((x & group) == group for group in groups))
        mask = conflict_certificate(label, 9, 0, 64, .001, .1,
                                    costs=costs, rng=random.Random(1))
        self.assertEqual(mask, (1<<1) | (1<<3) | (1<<8))

    def test_best_tree_with_all_conflicts_at_anchor(self):
        from functools import cache

        for triples in (1, 2):
            n = 1 + 3*triples
            size = 1 << n
            for base in range(4):
                labels = []
                for x in range(size):
                    label = (base >> (x & 1)) & 1
                    for j in range(triples):
                        block = (x >> (1 + 3*j)) & 7
                        label ^= block.bit_count() >= 2
                    labels.append(label)
                pivotal = [sum(1 << i for i in range(n)
                               if labels[x] != labels[x ^ (1 << i)])
                           for x in range(size)]
                unions = []
                for anchor in range(size):
                    supported = 0
                    for y in range(size):
                        flips = anchor ^ y
                        if labels[y] != labels[anchor] and not flips & ~pivotal[y]:
                            supported |= flips
                    unions.append(supported)

                @cache
                def best(mask, values):
                    # A stop can count only correctly labeled, compatible rows.
                    counts = [0, 0]
                    for z in range(size):
                        if z & mask == values and not mask & ~unions[z]:
                            counts[labels[z]] += 1
                    candidates = [max(counts)]
                    for i in range(n):
                        bit = 1 << i
                        if not mask & bit:
                            candidates.append(best(mask|bit, values)
                                              + best(mask|bit, values|bit))
                    return max(candidates)

                optimum = Fraction(best(0, 0), size)
                self.assertLessEqual(optimum, (1 + Fraction(3, 4)**triples)/2)
