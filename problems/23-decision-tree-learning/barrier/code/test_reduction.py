"""Independent small-scale replays of the reductions, using only unittest."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random
from unittest import TestCase

from reduction import (CSP, Edge, Branch, RowCode, Target, DrawFailure,
                       capped_draw, clone_layout, evaluate, extract, finite_margins, leaves, make_cover,
                       row_code, sample, scale, walk)


def parity_table(r):
    return RowCode(r, r-1, 2, tuple(x.bit_count() % 2 for x in range(1 << r)), (0, 1))


def faces(n, max_depth):
    # Deliberately independent of the generator's word packing.
    for k in range(max_depth+1):
        for tested in combinations(range(n), k):
            mask = sum(1 << i for i in tested)
            for answer in product((0, 1), repeat=k):
                yield mask, sum(v << i for i, v in zip(tested, answer))


class SourceTests(TestCase):
    def test_fixed_coin_sample(self):
        from reduction import draw_count, indexed_sample
        # Three indexed constraints. Both vertices have two copies.
        graph = CSP(2, 2, (Edge(0, 1, 9), Edge(0, 1, 6), Edge(1, 0, 1)))
        copies = clone_layout(graph)
        self.assertEqual(draw_count(graph, copies, 2), 144)
        distinct = Counter()
        requested = set()
        for seed in range(4096):
            def give(n):
                requested.add(n)
                return seed
            out = indexed_sample(graph, copies, 2, give)
            distinct[out.edges] += 1
        self.assertEqual(requested, {12})
        self.assertEqual(len(distinct), 144)
        self.assertEqual(Counter(distinct.values()), {28: 80, 29: 64})
        self.assertLessEqual(max(distinct.values())*24*144, 25*4096)
        with self.assertRaises(ValueError):
            indexed_sample(graph, copies, 2, lambda n: 1 << n)

    def test_weighted_clones(self):
        # Include a parallel edge, opposite orientations, and an isolated vertex.
        for rel in range(16):
            csp = CSP(4, 2, (Edge(0, 1, rel), Edge(1, 0, 6), Edge(0, 2, 9)))
            clones = clone_layout(csp)
            self.assertLessEqual(len(clones.owner), 3*csp.n)
            weights = Counter()
            for e in csp.edges:
                for u, v in product(clones.blocks[e.u], clones.blocks[e.v]):
                    weights[Edge(u, v, e.relation)] += Fraction(
                        1, len(csp.edges)*len(clones.blocks[e.u])*len(clones.blocks[e.v]))
            self.assertEqual(sum(weights.values()), 1)
            for i in range(len(clones.owner)):
                self.assertLessEqual(sum(w for e, w in weights.items() if i in (e.u, e.v)),
                                     Fraction(1, csp.n))
            def val(labels):
                return sum(w for e, w in weights.items() if e.accepts(2, labels[e.u], labels[e.v]))
            self.assertEqual(max(map(val, product(range(2), repeat=len(clones.owner)))),
                             max(Fraction(csp.score(z), len(csp.edges))
                                 for z in product(range(2), repeat=csp.n)))
            drawn = sample(csp, clones, 12, Random(71).getrandbits)
            for e in drawn.edges:
                self.assertIn(Edge(clones.owner[e.u], clones.owner[e.v], e.relation), csp.edges)

    def test_capped_draw(self):
        with self.assertRaises(DrawFailure):
            capped_draw(5, 12, lambda b: (1 << b)-1)
        self.assertEqual(capped_draw(1, 1, lambda _: 0), 0)

    def test_all_binary_rectangles(self):
        # All 16 binary relations, also if both endpoints share a group.
        for q in (2, 3):
            for rel in range(1 << (q*q)):
                for h in (1, 2):
                    e = Edge(0, 1, rel)
                    g = make_cover(CSP(2, q, (e,)), h)
                    for labels in product(range(q), repeat=2):
                        self.assertEqual(not g.missing(g.witness(labels)), e.accepts(q, *labels))
                    for subset in range(1 << len(g.rows)):
                        chosen = [i for i in range(len(g.rows)) if subset >> i & 1]
                        left = {g.rows[i][1][0] for i in chosen if g.rows[i][0] == 0}
                        right = {g.rows[i][1][-1] for i in chosen if g.rows[i][0] == 1//h}
                        possible = any((rel >> (a*q+b)) & 1 for a in left for b in right)
                        self.assertEqual(not g.missing(chosen), possible)
                    for name, hit in zip(g.names, g.incidence):
                        _, p, r = name
                        self.assertFalse(any(p >> a & 1 and r >> b & 1 and e.accepts(q, a, b)
                                             for a, b in product(range(q), repeat=2)))
                        self.assertEqual(len(hit), len(set(hit)))

    def test_row_gap(self):
        graph = CSP(4, 2, (Edge(0, 1, 9), Edge(0, 1, 6), Edge(2, 3, 1), Edge(2, 3, 8)))
        for h in (1, 2, 4):
            cover = make_cover(graph, h)
            for labels in product(range(2), repeat=4):
                missing = cover.missing(cover.witness(labels))
                self.assertEqual(len({cover.names[j][0] for j in missing}),
                                 len(graph.edges)-graph.score(labels))

    def test_scale_without_floating_point(self):
        for q in (2, 3, 7):
            for t in range(1, 14):
                p = scale(q**(4*t), q, 100)
                self.assertEqual(p.h, t)
                self.assertLessEqual(64*100*p.b*4**(q+1), 1 << p.b)
                self.assertEqual(p.b, scale(q**4, q, 100).b)
                self.assertEqual(p.W, (8*p.b+p.B)*2*q**t+p.B)
                self.assertEqual(p.D, 10*p.log_s)
                self.assertEqual(p.log_inverse_error, p.W+4)
                if t > 1:
                    prev = scale(q**(4*t)-1, q, 100)
                    self.assertEqual(prev.h, t-1)
                    self.assertEqual(prev.B, p.B)

    def test_large_integer_margins(self):
        # N itself is materialized as an integer. Neither a graph nor a
        # row table of this size is materialized. The adjacent choices
        # on this grid straddle the exception-budget threshold.
        self.assertTrue(all(finite_margins(1 << (4*2**21), 2, 1, 1 << 66).values()))
        short = finite_margins(1 << (4*2**20), 2, 1, 1 << 66)
        self.assertEqual([k for k, ok in short.items() if not ok], ["exception_budget"])
        self.assertFalse(finite_margins(1 << (4*2**10), 2, 1, 1)["value_tail"])


class GadgetTests(TestCase):
    def test_slot_coverage_and_capacity(self):
        c = parity_table(2)
        with self.assertRaises(ValueError):
            Target(1, ((0,), (0,), (0,)), c, 1, 2, 1, list_limit=1)
        with self.assertRaises(ValueError):
            Target(1, ((0,),), c, 1, 2, 1, list_limit=0)
        # Two rows with partially intersecting lists. Verify every label
        # by decoding the raw bits, independently of the tree compiler.
        o = Target(2, ((0, 1), (0,), (1,)), c, 1, 4, 1, list_limit=2)
        t = o.compile_cover((0, 1))
        self.assertEqual(o.n, 13)
        self.assertEqual(o.lists, ((0, 1), (), (0, 2), ()))
        # Slots 0,2 share event 0. They disagree on events 1 and 2.
        # The 0-2 bit comes immediately after the 0-1 bit.
        self.assertEqual(o.pair[0, 2], 8)
        self.assertFalse(o.terms[0].fixed & 256)
        self.assertTrue(o.terms[1].fixed & 256 and o.terms[2].ones & 256)
        for x in range(1 << 13):
            self.assertEqual(o.success(0, x), o.success(0, x ^ 256))
            self.assertEqual(o(x), evaluate(t, x))

    def test_full_slot_pipeline_limits(self):
        g = make_cover(CSP(2, 2, (Edge(0, 1, 9),)), 2)
        # A satisfying row in the same-group example meets all nine
        # terms. Four colors of capacity two cannot represent that row.
        code = RowCode(3, 1, 4, tuple((x & 3) ^ (3 if x & 4 else 0)
                                     for x in range(8)), tuple(range(4)))
        with self.assertRaises(ValueError):
            Target(len(g.rows), g.incidence, code, 1, 16, 1, list_limit=2)
        o = Target(len(g.rows), g.incidence, code, 1, 5, 1, list_limit=3)
        self.assertEqual([len(o.lists[i]) for i in o.offers[3]], [3, 3, 3, 0])
        self.assertEqual(len(o.pair), 3*comb(5, 2))
        self.assertEqual(o.n, 12 + 9 + 3*comb(5, 2))
        for j, event in enumerate(o.terms):
            self.assertLessEqual(event.support.bit_count(), 8*len(event.rows)+1)
            for row, color in event.rows:
                self.assertIn(j, o.lists[o.offers[row][color]])

    def test_exact_table(self):
        for b in (1, 2):
            code = row_code(b)
            self.assertEqual(code.check(), sum(comb(8*b, j)*(1 << (b+j)) for j in range(b+1)))
        with self.assertRaises(ValueError):
            RowCode(2, 1, 2, (0, 0, 1, 1), (0, 2)).check()

    def test_toy_cover_and_tree(self):
        # Two candidates can survive the first stage. Some words have more
        # than one successful term, and repeated queries occur in the tree.
        incidence = ((0, 1), (0, 2), (1, 2))
        oracle = Target(3, incidence, parity_table(2), 1, 2, 1)
        self.assertEqual((oracle.n, oracle.W), (10, 6))
        for cover in ((0, 1), (1, 2), (0, 2)):
            tree = oracle.compile_cover(cover)
            self.assertEqual(sum(1 << (oracle.n-p.bit_count())
                                 for p, _, _ in walk(tree, oracle.n)), 1 << oracle.n)
            for x in range(1 << oracle.n):
                # Decode independently, including little-endian row order.
                a, b, c = x & 3, (x >> 2) & 3, (x >> 4) & 3
                direct = (
                    (a in (0, 3) and b in (0, 3) and (a == 0 or b == 0)
                     and x & 64 and not x & 512)
                    or (a in (1, 2) and c in (0, 3) and (a == 1 or c == 0)
                        and x & 128 and x & 512)
                    or (b in (1, 2) and c in (1, 2) and (b == 1 or c == 1) and x & 256))
                self.assertEqual(int(bool(direct)), oracle(x))
                self.assertEqual(oracle(x), evaluate(tree, x))
            self.assertIsNotNone(extract(oracle, tree, oracle.n))
            self.assertGreater(leaves(tree), 1)
        with self.assertRaises(ValueError):
            oracle.compile_cover([0])

    def test_all_faces_and_local_words(self):
        for h in (0, 1, 2):
            # Same cluster and different row degrees, with one nullary term.
            t = Target(2, ((0, 1), (0,), ()), parity_table(2), h, 2, 1)
            for j, term in enumerate(t.terms):
                local = list(t.words(j))
                expected = {x & term.support for x in range(1 << t.n) if t.success(j, x)}
                self.assertEqual(set(local), expected)
                self.assertEqual(len(local), len(expected))
            positives = [x for x in range(1 << t.n) if t(x)]
            for p, v in faces(t.n, t.n):
                count = sum(x & p == v for x in positives)
                self.assertEqual(t.zero_certificate(p, v), count == 0)
                if count:
                    self.assertGreaterEqual(count * (1 << t.W), 1 << (t.n-p.bit_count()))
                cert = t.force_one(p, v)
                if cert is not None:
                    j, extra, val = cert
                    self.assertFalse(p & extra)
                    self.assertLessEqual(extra.bit_count(), t.W)
                    self.assertTrue(all(t.success(j, x) for x in range(1 << t.n)
                                        if x & (p | extra) == v | val))

    def test_inconsistent_branches_and_depth(self):
        t = Target(1, ((0,),), parity_table(2), 1, 1, 1)
        # One 0 leaf is inconsistent, and the other is the private-bit pin.
        bad = Branch(0, Branch(0, 1, 0), 1)
        self.assertIsNone(extract(t, bad, 10))
        good = Branch(2, Branch(2, 0, 1), 1)
        self.assertIsNone(extract(t, good, 0))
        self.assertEqual(extract(t, good, 1), (4, 0))
        self.assertIsNone(extract(t, 0, 0))
        with self.assertRaises(ValueError):
            extract(t, Branch(t.n, 0, 0), 1)


class InterfaceTests(TestCase):
    def test_adaptive_queries_and_lift(self):
        from reduction import Scale, use_learner
        t = Target(1, ((0,),), parity_table(2), 1, 1, 1)
        params = Scale(h=1, k=1, b=1, B=1, W=3, D=6, log_s=8, log_inverse_error=7)
        calls = []

        def fake(oracle, n, s, inv):
            calls.append((n, s, inv))
            if len(calls) == 1:
                return None
            # Deliberately adaptive. Check every assignment of the four
            # non-dummy bits, also in a translated copy.
            def read(mask, prefix, available):
                if not available:
                    return oracle(prefix)
                chosen = available[oracle(prefix | (1 << (n-1))) % len(available)]
                rest = tuple(j for j in available if j != chosen)
                return Branch(chosen, read(mask | 1 << chosen, prefix, rest),
                              read(mask | 1 << chosen, prefix | 1 << chosen, rest))
            return read(0, 0, (0, 1, 2, 3))
        leaf = use_learner(t, params, fake)
        self.assertEqual(calls, [(512, 512, 512)] * 2)
        self.assertIsNotNone(leaf)
        p, v = leaf
        self.assertTrue(all(not t(x) for x in range(8) if (x & p) == v))
        self.assertIsNone(use_learner(t, params, lambda *_: 0))
        self.assertIsNone(use_learner(t, params, lambda *_: Branch(512, 0, 0)))
        # The valid first path must not hide a malformed sibling.
        self.assertIsNone(use_learner(t, params, lambda *_: Branch(2, 0, 7)))

    def test_independent_validation(self):
        from reduction import Scale, validate_learner, within_budget
        o = Target(1, ((0,),), parity_table(2), 1, 1, 1)
        p = Scale(h=1, k=1, b=1, B=1, W=o.W, D=16, log_s=13, log_inverse_error=7)
        calls = []
        samples = []
        rng = Random(109)

        def getbits(n):
            samples.append(n)
            return rng.getrandbits(n)

        def solve(oracle, n, size, inv):
            calls.append((n, size, inv))
            if len(calls) == 1:
                return None
            # Exact tree on the four relevant coordinates. Its values come
            # only from membership answers, before any validation points.
            def build(i, x):
                if i == 4:
                    return oracle(x)
                return Branch(i, build(i+1, x), build(i+1, x | (1 << i)))
            return build(0, 0)
        self.assertTrue(validate_learner(o, p, solve, getbits, 1))
        self.assertEqual(calls, [(16384,)*3]*2)
        self.assertEqual(samples, [16384]*1024)
        self.assertFalse(validate_learner(o, p, lambda *_: 0, lambda _: 1 << o.n, 1))
        self.assertFalse(validate_learner(o, p, lambda *_: Branch(0, 1, 2), getbits, 1))
        with self.assertRaises(ValueError):
            validate_learner(o, p, solve, getbits, 2)
        s = Branch(1, 0, 1)
        self.assertTrue(within_budget(Branch(0, s, s), 2, 4))
        self.assertFalse(within_budget(Branch(0, s, s), 2, 3))

    def test_dummy_bits_remain_free(self):
        from reduction import extract_lifted
        t = Target(1, ((0,),), parity_table(2), 1, 1, 1)
        pred = Branch(4, 1, Branch(3, Branch(2, 0, 1), 1))
        self.assertEqual(extract_lifted(t, 5, pred, 2), (4, 0))
        self.assertIsNone(extract_lifted(t, 5, pred, 1))

    def test_no_bad_sample_substitution(self):
        from reduction import sample_target
        csp = CSP(16, 2, (Edge(0, 1, 9),))
        with self.assertRaises(ValueError):
            sample_target(csp, 1, 10, Random(5).getrandbits)

    def test_wide_off_promise_zero_leaf_is_rejected(self):
        # All guards fixed to zero give a valid *wide* zero certificate.
        # A tree is free to supply it off promise. The decoder must reject it.
        from reduction import extract_lifted
        t = Target(2, ((0,), (1,)), parity_table(2), 1, 2, 2)
        depth = 1
        chain = 0
        for i in range(t.n-1, -1, -1):
            chain = Branch(i, chain, 1)
        self.assertIsNotNone(extract(t, chain, t.n))
        self.assertIsNone(extract(t, chain, depth))
        self.assertIsNone(extract_lifted(t, t.n+1, chain, depth))
