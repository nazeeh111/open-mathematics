from fractions import Fraction
import random
import unittest

from orbit_learner import Tree
from precision_guard import learn_via_padding, make_padding


class PrecisionGuardTests(unittest.TestCase):
    def test_three_promises(self):
        for n in (1, 3, 19):
            for a, b, t in ((1, 1, 1), (2, 3, 2), (3, 4, 1)):
                g = make_padding(n, Fraction(1, 13), a, b, t)
                excess = Fraction(n, 1 << g.guards)
                self.assertLessEqual(excess * g.dimension**a, 1)
                self.assertLessEqual(excess**b, g.accuracy**(b-1))
                self.assertLessEqual(excess**t, g.accuracy**t * g.dimension)

    def test_fixed_dummy_may_be_bad(self):
        z, o = Tree(), Tree(label=1)
        h = Tree(bit=1, zero=o, one=z)
        g = make_padding(1, 1, 1, 1, 1)
        rng = random.Random(43)
        self.assertEqual({g.decode(h, rng)(0) for _ in range(32)}, {0, 1})

    def test_oracle_and_decoder(self):
        def payload(x):
            return x & 1
        def mock(f, N, S, eps):
            m = S - 2
            base = N - m
            high = ((1 << m)-1) << base
            self.assertEqual(f(high | 1), 1)
            self.assertEqual(f(high | 3), 1)
            self.assertEqual(f(1), 0)
            return Tree(bit=0, zero=Tree(), one=Tree(label=1))
        h = learn_via_padding(payload, 1, 2, Fraction(1, 4), 1, 2, 1,
                              mock, rng=random.Random(23))
        self.assertEqual([h(x) for x in range(2)], [0, 1])
