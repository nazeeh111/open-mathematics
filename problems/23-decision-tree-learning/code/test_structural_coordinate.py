from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

from structural_coordinate import cutoff, select_coordinate


class StructuralCoordinate(unittest.TestCase):
    def test_noisy_influence_identity(self):
        d, t = 3, F(3, 4)
        points = range(1 << d)
        noise = [((1-t)/2)**h.bit_count() * ((1+t)/2)**(d-h.bit_count()) for h in points]
        for table in range(256):
            sign = [1 if table & (1 << x) else -1 for x in points]
            hats = [F(sum(sign[x] * (-1)**((x & a).bit_count()) for x in points), 8)
                    for a in points]
            for i in range(d):
                delta = [(sign[x] - sign[x ^ (1 << i)]) // 2 for x in points]
                joint = sum(noise[h] * sum(delta[x]*delta[x^h] for x in points) / 8
                            for h in points)
                spectral = sum(t**a.bit_count() * hats[a]**2 for a in points if a & (1 << i))
                self.assertEqual(joint, spectral)
            for group in range(1, 8):
                # Resample the group afresh, leaving its complement unchanged.
                disagrees = sum(sign[x] != sign[(x & ~group) | (y & group)]
                                for x, y in product(points, repeat=2))
                self.assertEqual(F(2*disagrees, 64),
                                 sum(hats[a]**2 for a in points if a & group))

    def test_sampler_and_exact_depth(self):
        self.assertEqual(cutoff(1, F(1, 2)), 5)
        self.assertEqual(cutoff(3, F(1, 4)), 8)
        self.assertEqual(select_coordinate(lambda x: bool(x & 4), 5, 2,
                                           F(1, 4), Random(10), pairs=100), 2)
