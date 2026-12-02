"""Exact checks for the random-split lower bounds."""
from fractions import Fraction as F
import unittest


def spectrum(values):
    values = list(values)
    size = len(values)
    stride = 1
    while stride < size:
        for base in range(0, size, 2*stride):
            for j in range(base, base+stride):
                a, b = values[j], values[j+stride]
                values[j], values[j+stride] = a+b, a-b
        stride *= 2
    return [F(v, size) for v in values]


def mean_degree(values):
    masses = [c*c for c in spectrum(values)]
    return sum(i.bit_count()*v for i, v in enumerate(masses))/sum(masses)


class RandomSplits(unittest.TestCase):
    def test_false_tribe_and_product_degree(self):
        for k in range(1, 8):
            tribe = [1]*((1 << k)-1) + [0]
            self.assertEqual(mean_degree(tribe), F(k, 2*((1 << k)-1)))
        # A fresh gate with two two-bit tribes, an earlier false tribe,
        # and three free parity bits. The derivative factors on these blocks.
        earlier = [1, 1, 1, 0]
        gate = [int(x & 3 == 3 or x >> 2 == 3) for x in range(16)]
        parity = [(-1)**x.bit_count() for x in range(8)]
        joined = [a*b*c for a in earlier for b in gate for c in parity]
        self.assertEqual(mean_degree(joined), mean_degree(earlier)+mean_degree(gate)+3)

    def test_address_scores_after_a_payload_query(self):
        # Two free address bits; one chosen bit of payload block zero is fixed.
        widths = [1, 2, 2, 2]
        def label(x):
            address = x & 3
            word = x >> (2+sum(widths[:address]))
            return (-1)**((word & ((1 << widths[address])-1)).bit_count())
        coeff = spectrum(label(x) for x in range(1 << (2+sum(widths))))
        for t in (F(3, 4), F(7, 8), F(1)):
            scores = [sum(t**a.bit_count()*v*v for a, v in enumerate(coeff) if a & (1 << i))
                      for i in range(2+sum(widths))]
            self.assertEqual(scores[-1], t**2*(1+t)**2/16)
            self.assertGreaterEqual(sum(scores[2:]), 3*2*t**4/4)
            self.assertLessEqual(sum(scores[:2]), 2)
