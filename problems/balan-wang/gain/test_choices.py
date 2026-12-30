"""Independent finite minimization of the limiting costs."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

from check_powers import optimum, SPECIAL


def path_cost(x, seq):
    k = seq[0]
    # Every interval pays the common coefficient cost plus a moment
    # and its own upper width. End at the wide scale.
    d = 2*k*(3+x) / ((2-x)*k-4)
    result = 3*d+8+seq[-1]
    for a, b in zip(seq, seq[1:]):
        result = max(result, 6+a+(1+Q(2, b))*d+(b == 2))
    return result


def independent(x, target):
    # Any chain which could strictly improve target must pass
    # both the first and last lower bounds before enumeration.
    values = []
    for k in range(4, 35, 2):
        if (2-x)*k <= 4:
            continue
        d = 2*k*(3+x) / ((2-x)*k-4)
        if max(k+6+d, 3*d+10) > target:
            continue
        pool = range(k-2, 1, -2)
        for j in range(len(pool)+1):
            for suffix in combinations(pool, j):
                values.append(path_cost(x, (k, *suffix)))
    return min(values)


class Chains(unittest.TestCase):
    def test_independent(self):
        for x in (Q(0), Q(1, 7), Q(3, 8), Q(1, 2), Q(4, 5), Q(1)):
            cost, path = optimum(x)
            self.assertEqual(path_cost(x, path), cost)
            self.assertEqual(independent(x, cost), cost)

    def test_shortcut_cost(self):
        for x, orders, n, _ in SPECIAL:
            self.assertEqual(path_cost(x, orders), n)
            self.assertGreater(path_cost(x, orders[:1]), n)
