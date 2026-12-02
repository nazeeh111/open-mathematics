"""Exact finite checks for the two counterexamples in support-overlap.md."""

from fractions import Fraction
from itertools import product
import unittest


class OverlapBounds(unittest.TestCase):
    def test_translated_interval_strategy(self):
        for n in range(1, 5):
            size = 1 << n
            for queries, omissions in product(range(size + 1), repeat=2):
                extra = min(size - queries, max(1, omissions))
                for target in range(size):
                    successes = 0
                    for mask in range(size):
                        queried = {x ^ mask for x in range(queries)}
                        if target in queried:
                            successes += 1
                        elif omissions == 0:
                            successes += target == (queries ^ mask)
                        else:
                            omitted = {x ^ mask for x in range(queries, queries + extra)}
                            self.assertLessEqual(len(omitted), omissions)
                            successes += target in omitted
                    self.assertEqual(successes, queries + extra)

    def test_untouched_addressing_copy(self):
        for d in (1, 2):
            size = 1 << d
            width = size + d

            def address(x):
                return (x >> (d + (x & (size - 1)))) & 1

            labels = [address(x) ^ address(x >> width) for x in range(1 << (2 * width))]
            for split in range(2 * width):
                start = width if split < width else 0
                for bit in range(start, start + width):
                    influences = [0, 0]
                    for x, label in enumerate(labels):
                        influences[(x >> split) & 1] += label != labels[x ^ (1 << bit)]
                    expected = Fraction(1, 2 if bit - start < d else size)
                    self.assertEqual([Fraction(count, len(labels) // 2) for count in influences],
                                     [expected, expected])


if __name__ == '__main__':
    unittest.main()
