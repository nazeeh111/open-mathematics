"""Differential and negative controls for the direct reduction."""
import unittest
from dataclasses import replace
from fractions import Fraction
from itertools import combinations, product
from random import Random

from erasure import Field, Grid, combine, consistent, evaluate, inner, parity
from extraction import decode, extract, zero_paths
from local_tests import Cover, Local, Test, draw, max_respected, subsets, violated
from pointers import Oracle, intersection, run, size, subset_count, threshold
from replay import example, small
from witness import (basis_clauses, carve, check, equality_graph, violation_polynomial,
                     witness)


class Erasures(unittest.TestCase):
    def test_field(self):
        for b in range(1, 7):
            f = Field(b)
            for x in range(1, f.size):
                self.assertEqual(f.mul(x, f.inv(x)), 1)
            for x, y, z in product(range(min(f.size, 9)), repeat=3):
                self.assertEqual(f.mul(x, y ^ z), f.mul(x, y) ^ f.mul(x, z))

    def test_distance(self):
        for b in range(1, 11):
            matrix = inner(b)
            self.assertLessEqual(16*b, len(matrix))
            self.assertLess(len(matrix), 32*b)
            self.assertGreater(min(evaluate(matrix, i).bit_count()
                                   for i in range(1, 1 << b)), len(matrix)//8)

    def test_linear(self):
        rng = Random(101)
        for n in range(1, 7):
            for _ in range(200):
                eqs = [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(9)]
                brute = any(all(parity(x & a) == b for a, b in eqs) for x in range(1 << n))
                self.assertEqual(consistent(eqs), brute)

    def test_grid(self):
        for side, m in ((2, 12), (2, 11), (3, 21)):
            g = Grid(3, 2, side, m)
            matrix = g.generator()
            width = len(inner(g.bits))
            for h, (x, y) in enumerate(product(range(side), repeat=2)):
                part = matrix[(x*8+y)*width:(x*8+y+1)*width]
                for i in range(m):
                    self.assertEqual(evaluate(part, 1 << i),
                                     evaluate(inner(3), (1 << i) >> (3*h) & 7))

    def test_damage(self):
        rng = Random(77)
        g = Grid(3, 2, 2, 12)
        matrix = g.generator()
        for _ in range(24):
            # Maximize the number of spoiled symbols for the given budget.
            erased = {64*a+b for a in rng.sample(range(64), 4) for b in rng.sample(range(64), 8)}
            self.assertEqual(len(erased), g.length//128)
            for i in range(12):
                support = g.repair(matrix, erased, i)
                self.assertLessEqual(len(support), 8*64)
                self.assertTrue(erased.isdisjoint(support))
                self.assertEqual(combine(matrix, support), 1 << i)
        with self.assertRaises(ValueError):
            g.repair(matrix, range(len(matrix)), 0)


class Families(unittest.TestCase):
    def test_adaptive_lists(self):
        # Check by enumerating sets of messages instead of symbol masks.
        for table in (example().table, tuple(product(range(2), repeat=3))):
            alphabet = 1 + max(map(max, table))
            for budget in range(8):
                want = max(len(words) for words in subsets(len(table), len(table))
                           if sum(len({table[w][i] for w in words})
                                  for i in range(len(table[0]))) <= budget)
                self.assertEqual(max_respected(table, alphabet, budget), want)

    def test_local_projection(self):
        for clauses in (((1,), (-1,)), ((-1,),), ((1, -1),), ()):
            inst = replace(small(False), clauses=clauses)
            for t in inst.tests(2):
                self.assertEqual(inst.locally_possible(t), any(inst.passes(x, t)
                                                               for x in (0, 1)))
        system = example()
        rng = Random(287)
        for _ in range(450):
            test = Test(tuple((b, (rng.randrange(16), rng.randrange(16))) for b in range(3)),
                        tuple(rng.sample(range(8), rng.randrange(9))))
            self.assertEqual(system.locally_possible(test),
                             any(system.passes(x, test) for x in range(8)))

    def test_joint_message(self):
        system = example()
        test = Test(((0, (5, 9)), (1, (5, 9))), (0, 2))
        self.assertFalse(system.locally_possible(test))
        for b in test.blocks:
            self.assertTrue(system.locally_possible(Test((b,), test.clauses)))
        self.assertEqual([system.accepted_words(m) for _, m in test.blocks],
                         [(0, 7), (0, 7)])

    def test_missing_witness(self):
        system = example()
        rows = [system.row(b, j, a) for b in range(3)
                for j, a in ((0, 0), (0, 2), (1, 0), (1, 3))]
        cert = witness(system, rows, 4, 2, 1)
        self.assertEqual(cert.forms, (0, 1, 0))
        self.assertNotIn(15, [evaluate(system.generator[:4], x) for x in range(8)])
        self.assertTrue(check(system, rows, cert.test, 3))
        self.assertFalse(check(system, rows, cert.test, 1))
        self.assertFalse(check(system, rows, replace(cert.test, blocks=cert.test.blocks[:1]), 3))
        self.assertFalse(check(system, rows, replace(cert.test, clauses=(0,)), 3))
        self.assertFalse(check(system, rows + [system.row(0, 0, 1)], cert.test, 3))
        self.assertFalse(check(system, rows, Test(cert.test.blocks*2, (0, 2)), 5))
        self.assertIsNone(decode(system, rows, 1, limit=4, word_cap=2, max_small=1))
        self.assertEqual(decode(example(2), rows, 1, limit=4, word_cap=2, max_small=1), 2)

    def test_cover_not_unique(self):
        for missing in range(4):
            clauses = tuple(tuple(-(i+1) if (x >> i) & 1 else i+1 for i in range(2))
                            for x in range(4) if x != missing)
            system = Local(2, clauses, (1, 2), ((0, 1),), 4, tuple((i,) for i in range(4)))
            cover = system.build(2)
            self.assertFalse(cover.missed(system.assignment(missing)))
            for selected in subsets(4, 2):
                if cover.missed(selected):
                    continue
                self.assertEqual(decode(system, selected, 2, limit=2, word_cap=2,
                                        max_small=0), missing)

    def test_clause_span(self):
        all_clauses = tuple(product((-3, -2, -1, 1, 2, 3), repeat=3))
        for forms in product(range(4), repeat=3):
            chosen = basis_clauses(all_clauses, forms)
            self.assertLessEqual(len(chosen), 4)
            for c in all_clauses:
                terms = violation_polynomial(c, forms)
                for y in range(4):
                    self.assertEqual(sum(y & mask == mask for mask in terms) & 1,
                                     violated(c, evaluate(forms, y)))
            for y in range(4):
                self.assertTrue(any(violated(all_clauses[i], evaluate(forms, y))
                                    for i in chosen))

    def test_empty(self):
        inst = small(False)
        incidence = inst.build(2)
        self.assertIn(frozenset(), incidence.members)
        self.assertIsNone(incidence.optimum())
        self.assertEqual(Cover(2, ()).optimum(), ())
        with self.assertRaises(ValueError):
            Oracle(incidence, 2)
        with self.assertRaises(ValueError):
            Oracle(Cover(2, ()), 2)
        with self.assertRaises(ValueError):
            Oracle(Cover(2, (frozenset({1}),)*3), 2, 1)
        with self.assertRaises(ValueError):
            draw(1, ((1,),), (1, 1, 1), 3, 1, 2, 1, Random(1).getrandbits)

    def test_carving(self):
        rng = Random(354)
        for n in (8, 13, 19, 60):
            for _ in range(8):
                inst = draw(1, ((1,),), (1,)*64, 3, n, 2, 2, rng.getrandbits)
                adj = equality_graph(inst, inst.assignment(1), 2, 8)
                for rho in (Fraction(1, 8), Fraction(1, 2), Fraction(1)):
                    parts, deleted = carve(adj, rho)
                    pos = {i: c for c, part in parts for i in part}
                    self.assertLessEqual(len(deleted), rho*len(adj))
                    self.assertEqual(set(pos) | set(deleted), set(range(len(adj))))
                    self.assertEqual(len(pos), sum(len(p) for _, p in parts))
                    for x, z in pos.items():
                        self.assertTrue(all(v not in pos or pos[v] == z for v in adj[x]))


class Pointer(unittest.TestCase):
    def test_counts(self):
        for n in range(1, 6):
            for a in range(1 + (1 << n)):
                comp = threshold(n, a)
                self.assertLessEqual(size(comp), n+1)
                self.assertEqual([run(comp, x) for x in range(1 << n)],
                                 [x < a for x in range(1 << n)])
                for pins in product((None, 0, 1), repeat=n):
                    m = sum(1 << j for j, b in enumerate(pins) if b is not None)
                    v = sum(1 << j for j, b in enumerate(pins) if b)
                    self.assertEqual(subset_count(n, m, v, a), sum(x & m == v for x in range(a)))

    def test_all_orientations(self):
        options = [frozenset(s) for s in subsets(3, 3) if s]
        checked = 0
        for family in product(options, repeat=3):
            cover = Cover(3, family)
            oracle = Oracle(cover, 3, 2)
            selected = cover.optimum()
            t = oracle.compile(selected)
            self.assertLessEqual(size(t), (1 << len(selected)) *
                                 ((1 << oracle.b)*(1+oracle.width))**oracle.p)
            for x in range(1 << oracle.dim):
                expected = oracle.direct(x)
                self.assertLessEqual(len(expected), 1)
                self.assertEqual(oracle(x), bool(expected))
                self.assertEqual(run(t, x), bool(expected))
                checked += 1
        self.assertEqual(checked, 343*512)

    def test_all_pins(self):
        options = [frozenset(s) for s in subsets(3, 3) if s]
        count = 0
        for family in product(options, repeat=3):
            cover = Cover(3, family)
            oracle = Oracle(cover, 3, 2)
            for indices in subsets(oracle.dim, len(cover.optimum())-1):
                for v in range(1 << len(indices)):
                    p = sum(1 << i for i in indices)
                    w = sum(((v >> j) & 1) << i for j, i in enumerate(indices))
                    e, m, a = oracle.witness(p, w)
                    self.assertIn(e, oracle.direct(a | w))
                    self.assertEqual((a ^ w) & m & p, 0)
                    count += 1
        self.assertEqual(count, 4339)

    def test_nonlinear_graph(self):
        # Two selected coordinates may be completely nonlinear functions
        # of the remainder. This cover has optimum five, above twice two.
        cover = Cover(5, tuple(frozenset({i}) for i in range(5)))
        oracle = Oracle(cover, 3, 3)
        for i, j in combinations(range(oracle.dim), 2):
            pivots = (1 << i) | (1 << j)
            e, m, a = oracle.witness(pivots)
            self.assertFalse(m & pivots)
            for free in (a, ((1 << oracle.dim)-1) & ~(pivots | m) | a):
                for u, v in product(range(2), repeat=2):
                    self.assertIn(e, oracle.direct(free | u << i | v << j))

    def test_balance_intersections(self):
        cover = Cover(4, (frozenset({0}), frozenset({1}), frozenset({2, 3})))
        for B in (1, 2, 3, 4):
            oracle = Oracle(cover, B, 3)
            hist = [len(oracle.direct(x)) for x in range(1 << oracle.dim)]
            self.assertLessEqual(max(hist), oracle.p)
            self.assertEqual(sum(bool(k) for k in hist),
                             sum(sign * (1 << (oracle.dim - m.bit_count()))
                                 for sign, (m, _) in oracle.simultaneous()))
            cutoff = oracle.balanced_cut()
            self.assertEqual(sum(x < cutoff or hist[x] > 0 for x in range(len(hist))), len(hist)//2)
            for subset in combinations(oracle.terms, oracle.p + 1):
                self.assertIsNone(intersection(subset))

    def test_repetition_and_padding(self):
        t = (1, (1, 0, 1), (2, (1, 0, 1), 0))
        self.assertEqual(list(zero_paths(t, 5, 1)), [(2, 0)])
        self.assertEqual(list(zero_paths(t, 5, 2)), [(2, 0), (6, 6)])
        self.assertEqual(list(zero_paths(t, 5, 1, {1: 1})), [(4, 4)])
        with self.assertRaises(ValueError):
            list(zero_paths((5, 0, 1), 5, 2))
        system = small(True)
        o = Oracle(system.build(1), 2)
        t = o.compile((1,))
        padded = (o.dim, (o.dim+1, t, t), 1)
        self.assertIsNotNone(extract(o, padded, o.dim+2, o.dim+1))
        self.assertIsNone(extract(o, padded, o.dim+2, 0))


if __name__ == "__main__":
    unittest.main()
