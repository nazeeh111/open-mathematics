"""Public-witness approximation and exact rate-rounding controls."""
import unittest
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

from local_tests import Cover
from pointers import Oracle, run, size
from public_cover import greedy, learn, measured, sample_size
from scales import multiplicity, optimized_dimension, tuned_parameters


class PublicWitness(unittest.TestCase):
    def test_all_selections(self):
        # Include several simultaneous successes and a pointer whose owner
        # is not a member of its named set.
        cases = (
            (3, ((0,), (1,), (2,), (1, 2)), 1, 2),
            (4, ((0, 1), (1, 2), (0, 3)), 2, 2),
            (3, ((0, 1), (2,)), 3, 1),
        )
        comparisons = 0
        for rows, members, cluster, width in cases:
            cov = Cover(rows, tuple(map(frozenset, members)))
            oracle = Oracle(cov, cluster, width)
            outcomes = [oracle.direct(x) for x in range(1 << oracle.dim)]
            for k in range(rows+1):
                for selected in combinations(range(rows), k):
                    tree = oracle.compile_selection(selected)
                    upper = 2**k * (2**width * (1+oracle.width))**oracle.p
                    self.assertLessEqual(size(tree), upper)
                    missed = set(cov.missed(selected))
                    for x, wins in enumerate(outcomes):
                        self.assertEqual(run(tree, x), int(bool(wins - missed)))
                        comparisons += 1
            with self.assertRaises(ValueError):
                oracle.compile(())
            with self.assertRaises(ValueError):
                oracle.compile_selection((rows,))
        self.assertEqual(comparisons, 512 + 16384 + 512)

    def test_reports(self):
        # Greedy first takes the high-weight cross set. The remaining
        # columns deliberately need both rows of the optimal cover.
        cov = Cover(3, (frozenset([0, 1]), frozenset([0, 2]),
                        frozenset([1]), frozenset([2])))
        self.assertEqual(cov.optimum(), (1, 2))
        sequence = [0]*6 + [1]*6 + [2, 3]
        chosen, trace = greedy(cov, sequence, 2)
        self.assertEqual(chosen, (0, 1))
        self.assertEqual(trace, (14, 2, 1))
        for counts in product(range(5), repeat=4):
            reports = [j for j, c in enumerate(counts) for _ in range(c)]
            chosen, trace = greedy(cov, reports, 3)
            self.assertEqual(len(set(chosen)), len(chosen))
            self.assertEqual(trace[-1], 0)
            for a, b in zip(trace, trace[1:]):
                self.assertLessEqual(2*b, a)

    def test_nonuniform(self):
        cov = Cover(3, tuple(map(frozenset, ((0,), (1,), (2,), (0, 1)))))
        oracle = Oracle(cov, 1, 2)
        points = list(range(1 << oracle.dim))
        # Deterministic multiset with a high success rate and repeated reports.
        data = [x for x in points for _ in range(1 + 4*oracle(x) + (x == 45)*80)]
        self.assertGreater(sum(map(oracle, data)), len(data)//2)
        q, m = sample_size(cov.rows, 3, 0.25, 0.1)
        sample = (data * (1 + m//len(data)))[:m]
        for i in range(q+1):
            tree, _, trace = learn(oracle, sample, i)
            self.assertLessEqual(measured(tree, oracle, sample), trace[-1])
            self.assertLessEqual(Fraction(trace[-1], trace[0]), Fraction(2, 3)**i)
        self.assertEqual(measured(tree, oracle, points), 0)
        self.assertEqual(learn(oracle, [], q), (0, (), (0,)))


class Bounds(unittest.TestCase):
    def test_dimension(self):
        for a in range(3, 1025):
            tau = (a-1).bit_length()
            d = optimized_dimension(1 << a)
            self.assertGreaterEqual(d*d*tau, a)
            self.assertTrue(d == 2 or (d-1)**2*tau < a)

    def test_multiplier(self):
        for a in (256, 384, 512, 1000, 1024, 1200, 2048, 4096, 8192, 16384):
            for j in (-1, 0, 1):
                m = (1 << a)+j
                d, b, t, _, n, field = multiplicity(m, optimize=True)
                self.assertTrue(field)
                self.assertGreaterEqual(n, 4096*m)
                self.assertLess(n, 16384*m)
                r, bits, cap = tuned_parameters(m)
                self.assertLessEqual(4*bits, 3*r)
                self.assertTrue(t >= d*d and cap > 0)
                self.assertLessEqual(b, 2*isqrt(a * a.bit_length()))

    def test_locality_rounding(self):
        # A spare asymptotic half-power is too optimistic at this
        # finite size. Check the actual integer overhead.
        r, bits, cap = tuned_parameters((1 << 448)+1)
        self.assertEqual((r, bits), (344, 215))
        self.assertGreater(2*bits, r)
        self.assertGreater(cap, 0)
