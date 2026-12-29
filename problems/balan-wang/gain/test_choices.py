"""An independent minimization of the leading powers in the width estimates."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

from check_powers import necessary, plan


def path_cost(nu, orders):
    k = orders[0]
    delta = (6*nu+2)*k / Q((2*nu-1)*k-4*nu)
    theta = Q(nu, 2)
    u = Q(7+nu, 2)
    widths = [2+2*(delta+int(p == 2))/p for p in orders[1:]]
    widths.append(delta+(delta+u)/theta)
    return max(z+(delta+u+p)/theta for p, z in zip(orders, widths, strict=True))


class Chains(unittest.TestCase):
    def test_independent(self):
        # Enumerate every decreasing chain with first order at most 20.
        for nu in (1, 2):
            for k in range(6 if nu == 1 else 4, 21, 2):
                pool = range(k-2, 1, -2)
                paths = ((k, *s) for j in range(len(pool)+1) for s in combinations(pool, j))
                best = min(path_cost(nu, p) for p in paths)
                self.assertEqual(best, necessary(nu, k))

    def test_shortcut_cost(self):
        for nu in (1, 2):
            c = plan(nu)
            self.assertEqual(path_cost(nu, c.orders), c.n)
            self.assertGreater(path_cost(nu, c.orders[:1]), c.n)
