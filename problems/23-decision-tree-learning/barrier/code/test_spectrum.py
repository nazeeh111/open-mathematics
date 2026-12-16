"""Joint comparisons, three encodings and an independent truth-table transform."""

from fractions import Fraction
from itertools import product
from math import ceil, log2
from unittest import TestCase

from formulas import (balance_dnf, binary_polynomial, intersection_width, overlap_cap,
                      polynomial_value, union_mass, union_value)
from reduction import Branch, RowCode, Target, ceil_div, evaluate, leaves
from spectrum import (SUMMANDS, aggregate, compile_buckets, indicators, kushilevitz,
                      real_polynomial, walsh)


def transform(values, fourier):
    """In-place butterflies, independent of the symbolic construction."""
    v = list(values)
    bit = 1
    while bit < len(v):
        for start in range(0, len(v), 2*bit):
            for i in range(start, start+bit):
                a, b = v[i], v[i+bit]
                v[i], v[i+bit] = (a+b, a-b) if fourier else (a, b-a)
        bit *= 2
    denominator = len(v) if fourier else 1
    return {m: Fraction(c, denominator) for m, c in enumerate(v) if c}


def depth(t):
    return 1+max(depth(t.zero), depth(t.one)) if isinstance(t, Branch) else 0


def fixture():
    # Compact fixtures test the YES algorithm and the expansions. There
    # is no need for an affine table here. Affine cells have separate tests.
    return Target(2, ((0,),)*3 + ((1,),)*3, RowCode(1, 0, 2, (0, 1), (0, 1)),
                  0, 2, 1, list_limit=2, bucket_size=2, bucket_group=2)


class SpectrumTests(TestCase):
    def test_six_input_gate(self):
        table = []
        for x in range(64):
            y = sum(c * int(all(x & (1 << j) for j in subset))
                    for c, subset in SUMMANDS)
            self.assertEqual(y, kushilevitz(x))
            table.append(y)
        self.assertEqual(max(m.bit_count() for m in transform(table, False)), 3)
        for size in (1, 2, 3, 5, 6, 7, 17, 36, 37, 217):
            self.assertEqual(aggregate(size, 0), 0)
            self.assertTrue(all(aggregate(size, 1 << j) for j in range(size)))

    def test_three_balanced_descriptions(self):
        o = fixture()
        self.assertEqual(o.n, 11)
        raw = [indicators(o, x) for x in range(1 << o.n)]
        p = real_polynomial(o)
        spectrum = walsh(p)
        truth = [kushilevitz(mask) ^ z for z in (0, 1) for mask in raw]
        self.assertEqual(sum(truth), 1 << o.n)
        self.assertEqual(transform(truth, False), p)
        self.assertEqual(transform(truth, True), spectrum)
        self.assertEqual(sum(c*c for c in spectrum.values()), Fraction(1, 2))
        self.assertLessEqual(max(m.bit_count() for m in spectrum), 1+3*o.W)
        poly = binary_polynomial(o)
        self.assertEqual([polynomial_value(poly, x) for x in range(1 << (o.n+1))],
                         [mask.bit_count() % 2 ^ z for z in (0, 1) for mask in raw])
        self.assertEqual(union_mass(o), Fraction(sum(bool(v) for v in raw), len(raw)))
        self.assertGreater(max(mask.bit_count() for mask in raw), 1)
        self.assertTrue(any(kushilevitz(mask) != bool(mask) for mask in raw)
                        or any(kushilevitz(mask) != (mask.bit_count() % 2) for mask in raw))

    def test_comparator_size_and_depth(self):
        for count, cluster in product((1, 2), (1, 2, 3)):
            o = Target(2, ((0,),)*3 + ((1,),)*3,
                       RowCode(1, 0, 2, (0, 1), (0, 1)), 0, 2, 1,
                       list_limit=2, bucket_size=count, bucket_group=cluster)
            table = [indicators(o, x) for x in range(1 << o.n)]
            layer_one = max((t.support & ~o.bucket_bits[i // count]).bit_count()
                            for i, t in enumerate(o.terms))
            groups = ceil_div(ceil_div(6, count), cluster)
            P = ceil_div(len(o.lists), o.cluster)*2
            budget = 2 + 2 + P
            r = groups * (cluster + count*layer_one)
            for active in set(table):
                self.assertLessEqual(active.bit_count(), overlap_cap(o))
                support = 0
                for i, t in enumerate(o.terms):
                    if active >> i & 1:
                        support |= t.support
                self.assertLessEqual(support.bit_count(), intersection_width(o))
            for combine in (int_nonempty, parity, kushilevitz):
                tree = compile_buckets(o, (0, 1), combine)
                self.assertEqual([evaluate(tree, x) for x in range(len(table))],
                                 [combine(mask) for mask in table])
                self.assertLessEqual(depth(tree), budget+r)
                self.assertLessEqual(leaves(tree), (1 << budget) *
                                     ((cluster+1)*(1+layer_one)**count)**groups)

    def test_bucket_balance(self):
        o = Target(1, ((0,),)*4, RowCode(1, 0, 2, (0, 1), (0, 1)),
                   0, 2, 5, list_limit=2, bucket_size=2, bucket_group=2)
        n, f = balance_dnf(o)
        r = n - o.n-1
        self.assertEqual(r, intersection_width(o))
        self.assertLessEqual(max(mask.bit_count() for mask, _ in f),
                             max(o.W, ceil(log2(r+1))+1)+1)
        expected = (1-union_mass(o))*(1 << r)
        self.assertEqual(sum(union_value(f, (2*x+1) << o.n)
                             for x in range(1 << r)), expected)


def int_nonempty(mask):
    return int(bool(mask))


def parity(mask):
    return mask.bit_count() % 2
