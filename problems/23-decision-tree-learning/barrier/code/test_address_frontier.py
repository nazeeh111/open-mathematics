"""Exact profiles and recovery checks for the disjoint XOR embedding."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random
from unittest import TestCase

from address_frontier import Embedded, reduce_learning, select
from reduction import Branch, evaluate, leaves, walk


@lru_cache(None)
def distribution(t, mask):
    """Count values of t times conditional mean over each revealed assignment."""
    if t == 1:
        return Counter({1: 1, -1: 1}) if mask else Counter({0: 1})
    lmask = (mask >> 1) & ((1 << (t-1))-1)
    rmask = mask >> t
    left = distribution(t//2, lmask)
    right = distribution(t//2, rmask)
    result = Counter()
    if mask & 1:
        for v, c in left.items():
            result[2*v] += c << rmask.bit_count()
        for v, c in right.items():
            result[2*v] += c << lmask.bit_count()
    else:
        for v, c in left.items():
            for w, e in right.items():
                result[v+w] += c*e
    return result


def partitions(coords, width):
    """Unordered disjoint blocks. Each partition is produced once."""
    if not coords:
        yield ()
        return
    for k in range(min(len(coords), width)):
        for others in combinations(coords[1:], k):
            block = (coords[0],) + others
            rest = tuple(i for i in coords if i not in block)
            for tail in partitions(rest, width):
                yield (block,) + tail


def xor_distance(n, width, target):
    """Brute-force oracle for small n. Quotient out the constant sign."""
    @lru_cache(None)
    def signs(block):
        masks = [0]*(1 << len(block))
        for x in range(1 << n):
            index = sum(((x >> j) & 1) << i for i, j in enumerate(block))
            masks[index] |= 1 << x
        tables = [0]
        for part in masks[1:]:
            tables.extend([part ^ h for h in tables])
        return tables

    def errors(blocks, truth):
        if not blocks:
            disagreements = (truth ^ target).bit_count()
            yield min(disagreements, (1 << n)-disagreements)
        else:
            for table in signs(blocks[0]):
                yield from errors(blocks[1:], truth ^ table)

    return min(min(errors(order, 0)) for order in partitions(tuple(range(n)), width))


@lru_cache(None)
def shapes(s):
    if s == 1:
        return ((),)
    return tuple((left, right) for i in range(1, s)
                 for left in shapes(i) for right in shapes(s-i))


@lru_cache(None)
def size(tree):
    return 1 if not tree else size(tree[0]) + size(tree[1])


def completed(tree):
    """Yield (expansions, completed leaves, mass) before each internal test."""
    n = size(tree)
    stack = [(tree, 0)]
    tests = count = mass = 0
    while stack:
        root, depth = stack.pop()
        if not root:
            count += 1
            mass += 1 << (n-depth)
            continue
        yield tests, count, mass
        tests += 1
        a, b = sorted(root, key=size)
        stack.extend(((b, depth+1), (a, depth+1)))
    yield tests, count, mass


class Frontier(TestCase):
    def test_shape_bound(self):
        totals = 0
        for s in range(1, 12):
            for tree in shapes(s):
                totals += 1
                for b, count, mass in completed(tree):
                    self.assertGreaterEqual(count, b-(s.bit_length()-1))
                    self.assertGreaterEqual(mass*s, count << s)
                self.assertEqual((b, count, mass), (s-1, s, 1 << s))
        self.assertEqual(totals, 23714)

    def test_local_projection(self):
        checked = tight = 0
        for t in (1, 2, 4, 8):
            n = 2*t - 1
            for mask in range(1 << n):
                hist = distribution(t, mask)
                k = mask.bit_count()
                self.assertEqual(sum(hist.values()), 1 << k)
                self.assertTrue(all(hist[-v] == c for v, c in hist.items()))
                lhs = 2 * sum(abs(v)*c for v, c in hist.items())
                rhs = ((k+1) << k) - hist[0]
                self.assertLessEqual(lhs, rhs)
                checked += 1
                tight += (lhs == rhs)
                if t <= 4:
                    values = defaultdict(int)
                    for x in range(1 << n):
                        values[x & mask] += 1 - 2*select(x, 0, t)
                    actual = Counter(Fraction(t*v, 1 << (n-k)) for v in values.values())
                    self.assertEqual(hist, actual)
        self.assertEqual(checked, 32906)
        self.assertGreater(tight, 100)

    def test_small_xors(self):
        # Two address bits and four data bits. Unused padding is harmless
        # since some constant restriction is at least as good on average.
        table = sum(((x >> (2 + (x & 3))) & 1) << x for x in range(64))
        optima = [xor_distance(6, b, table) for b in (1, 2, 3)]
        self.assertEqual(optima, [24, 16, 16])
        # The two disjoint ANDs recover both addresses of weight one.
        witness = sum((((x & 1) & (x >> 3)) ^ ((x >> 1) & 1 & (x >> 4))) << x
                      for x in range(64))
        self.assertEqual((table ^ witness).bit_count(), optima[1])
        # Ratio check for the pair sum, after squaring.
        for j in range(2, 7):
            self.assertLessEqual(8*comb(j, 2)**2, 36*2**j)
        self.assertLess(7**2, 2*5**2)

    def test_first_cube(self):
        e = Embedded(1, 4)
        source = Branch(0, 1, 0)
        truth = e.exact(source)
        self.assertEqual(e.n, 16)
        self.assertEqual(leaves(truth), e.n)
        queries = []
        def f(x):
            queries.append(x)
            return 1-x

        tags = [e.query(f, x) for x in range(1 << e.n)]
        self.assertEqual(len(queries), 1 << 14)
        self.assertEqual(sum(tags), 1 << 15)
        self.assertEqual(tags, [evaluate(truth, x) for x in range(1 << e.n)])
        relevant = [j for j in range(e.n) if any(
            tags[x] != tags[x ^ (1 << j)] for x in range(len(tags)))]
        self.assertEqual(len(relevant), 13)
        self.assertEqual(e.restrict(truth, 0), source)

    def test_deeper_and_dummy_tests(self):
        # Here the replaced subtree lies strictly below the selected root.
        e = Embedded(2, 4, 3)
        truth = e.exact(Branch(0, 0, 1))
        paths = list(walk(truth, e.n))
        self.assertEqual(len(paths), leaves(truth))
        self.assertEqual(sum(y << (e.n-m.bit_count()) for m, _, y in paths), 1 << (e.n-1))
        self.assertEqual(e.start, 4)
        for mask, x, y in paths:
            for word in (x, x | (((1 << e.n)-1) ^ mask)):
                self.assertEqual(e.query(lambda z: z & 1, word), y)
        # A learner may test unused bits. Arbitrarily setting these to
        # zero can give the wrong answer on the whole decoded slice.
        padded = 0
        for i in range(7):
            padded = Branch(e.n-1-i, padded, truth)
        self.assertEqual(e.restrict(padded, 0), 0)
        self.assertEqual(e.restrict(padded, 1 << (e.n-e.z-2)), Branch(0, 0, 1))
        decoy = Branch(e.n-1, 0, truth)
        self.assertEqual(e.restrict(decoy, 0), 0)
        self.assertEqual(e.restrict(decoy, 1 << (e.n-e.z-2)), Branch(0, 0, 1))
        chain = truth
        for _ in range(1100):
            chain = Branch(0, chain, 0)
        self.assertEqual(e.restrict(chain, 0), Branch(0, 0, 1))

    def test_decoder(self):
        rng = Random(8173)
        calls = []
        def learn(oracle, n, s, eps, getbits):
            self.assertEqual((n, s, eps), (16384, 16384, Fraction(1, 16384)))
            e = Embedded(1, 128)
            # Choose the second membership query using the first response.
            result = oracle(0)
            self.assertNotEqual(result, oracle(1 << (e.start if result else e.z)))
            calls.append(result)
            if len(calls) == 1:
                return None
            if len(calls) == 2:
                return 0
            if len(calls) == 3:
                return Branch(n, 1, 0)
            return e.exact(Branch(0, result, 1-result))

        recovered = reduce_learning(lambda x: 1-x, 1, 2, Fraction(1, 4), learn, rng.getrandbits)
        self.assertEqual(calls, [1]*4)
        self.assertEqual(recovered, Branch(0, 1, 0))
