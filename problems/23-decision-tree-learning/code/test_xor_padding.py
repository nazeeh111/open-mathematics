import itertools
import random
import unittest
from fractions import Fraction

from orbit_learner import Tree
from xor_padding import address_value, reduce_learning


class XorPadding(unittest.TestCase):
    def test_implement_address(self):
        for k in (1, 2):
            for y in range(1 << (1 << k)):
                for a in range(1 << k):
                    self.assertEqual(address_value((y << k) | a, k), (y >> a) & 1)

    def test_derivative_obstruction(self):
        # Given the address, a predictor for the changed label may depend
        # arbitrarily on the chosen payload bits. Compute its exact optimum.
        k, m = 2, 4
        for size in range(m+1):
            for kept in itertools.combinations(range(m), size):
                mask = sum(1 << j for j in kept)
                for i in range(k):
                    errors = 0
                    for a in range(m):
                        hist = {}
                        for y in range(1 << m):
                            aux = (y << k) | a
                            change = address_value(aux,k) ^ address_value(aux ^ (1 << i),k)
                            hist.setdefault(y & mask, [0, 0])[change] += 1
                        errors += sum(min(counts) for counts in hist.values())
                    self.assertGreaterEqual(2 * errors, (m-size) * (1 << m))

    def test_restriction_and_selection(self):
        # Calls 1--3 intentionally return a bad candidate. The final call
        # simulates an exact black box for this known literal base function.
        calls = []
        def learner(oracle, dimension, leaf_bound, accuracy, rng):
            n, k, m = 1, 3, 8
            self.assertEqual((dimension, leaf_bound, accuracy),
                             (n+k+m, 2*m*2, Fraction(1,16)))
            calls.append(True)
            for point in range(1 << dimension):
                self.assertEqual(oracle(point), (point & 1) ^ address_value(point >> n, k))
            if len(calls) < 4:
                return Tree(label=0)
            def build(a, depth):
                if depth == k:
                    branches = [Tree(bit=0, zero=Tree(label=v), one=Tree(label=1^v))
                                for v in (0,1)]
                    return Tree(bit=n+k+a, zero=branches[0], one=branches[1])
                return Tree(bit=n+depth, zero=build(a,depth+1),
                            one=build(a | (1 << depth),depth+1))
            return build(0,0)
        tree = reduce_learning(lambda x: x & 1, 1, 2, Fraction(1,2), learner, random.Random(7))
        self.assertEqual(len(calls), 4)
        self.assertEqual([tree(0),tree(1)], [0,1])
        self.assertEqual(tree.leaves(), 2)
