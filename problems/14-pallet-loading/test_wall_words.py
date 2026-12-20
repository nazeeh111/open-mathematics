"""Check word reductions, the two modulus tests and actual restored layouts."""
from functools import lru_cache
from itertools import product
from math import gcd
import unittest

from cyclic import Grid, verify_grids
from mixed_strip import SearchLimit
from test_cyclic import can_place, replay
from wall_words import (_pairs, align, reduced_word, restore_core,
                        slope_floor, two_turns, word_core, word_grids)


def expand(word, lengths):
    return tuple(v for v, length in zip(word, lengths) for _ in range(length))


@lru_cache(None)
def outcomes(word, k):
    ans = set()
    for i in range(len(word)-k+1):
        if len(set(word[i:i+k])) == 1:
            ans.update(outcomes(word[:i]+word[i+k:], k))
    return ans or {word}


class TestWords(unittest.TestCase):
    def test_deletions(self):
        for size in range(8):
            for w in product(range(3), repeat=size):
                for k in range(1, 5):
                    runs = reduced_word(w, k)
                    actual = tuple(c for c, n in runs for _ in range(n))
                    self.assertEqual(outcomes(w, k), {actual})
        with self.assertRaises(ValueError):
            reduced_word((), 0)

    def test_stretch(self):
        words = [w for n in range(1, 7) for w in product((0, 1), repeat=n)]
        for a in range(1, 5):
            for x, y in product(words, repeat=2):
                if (set(x) != set(y) or x[0] != y[0] or x[-1] != y[-1] or
                        (len(x)-len(y)) % a):
                    continue
                p, q = align(x, y, a)
                self.assertEqual(sum(p), sum(q))
                self.assertTrue(all(i > 0 and (i-1) % a == 0 for i in p+q))
                self.assertTrue(all(l <= r for l, r in zip(expand(x, p), expand(y, q))))
        for x, y in (((1, 0), (0, 0)), ((0,), (0, 1, 0)), ((0,), (0, 0))):
            with self.assertRaises(ValueError):
                align(x, y, 2)
        x, y = align((0, 1, 0, 1, 0), (0, 0, 0, 1, 0), 2**256+9)
        self.assertEqual(sum(x), sum(y))
        self.assertGreater(sum(x), 2**256)

    def test_lattice(self):
        for a in range(3, 10):
            for b in range(3*a+1, 4*a):
                if gcd(a, b) != 1:
                    continue
                for m in range(2, a+1):
                    tau, z = min((-i*b % a, i) for i in range(1, m))
                    for beta in range(1, m):
                        L, k = min((i*b % a, i) for i in range(1, beta+1))
                        for F in ((m*b-1) % a+1, (m*b-1) % a+1+a):
                            def count(t):
                                return sum(1 for G in range(m-k*(t+F)//L, z*t//tau+1)
                                           if (t+b*G) % a == 0)
                            counts = [count(t) for t in range(a+1)]
                            first = next(i for i, n in enumerate(counts) if n)
                            self.assertEqual(slope_floor(a, b, beta, m, F), first)
                            args = a, b, m, F, k, L, z, tau
                            for i in {first-1, first, a}:
                                self.assertEqual(_pairs(*args, i), sum(counts[:i+1]))
        with self.assertRaises(ValueError):
            slope_floor(5, 502, 1, 4, 4)

    def test_small_inputs(self):
        checked = 0
        for a, b in ((2, 3), (2, 5), (3, 4), (3, 5), (4, 5)):
            for W in range(b, 10):
                for H in range(b, W+1):
                    n = W*H//(a*b)
                    args = W, H, a, b, n
                    plan = word_core(*args)
                    if plan is None:
                        continue
                    direct = can_place(*args)
                    checked += 1
                    if plan.mu_floor > plan.excess:
                        self.assertFalse(direct)
                    try:
                        grids = word_grids(*args)
                    except SearchLimit:
                        continue
                    self.assertEqual(grids is not None, direct)
                    if direct:
                        replay(self, W, H, a, b, sum(g.rows*g.columns for g in grids), grids)
        self.assertGreaterEqual(checked, 10)
        with self.assertRaises(SearchLimit):
            word_grids(5, 5, 2, 3, 4)
        self.assertIsNone(word_grids(13, 13, 3, 4, 14))
        self.assertIsNone(word_grids(14, 14, 3, 5, 13))
        self.assertIsNone(word_core(5, 7, 2, 3, 1))
        with self.assertRaises(ValueError):
            word_core(True, 4, 2, 5, 7)

    def test_period_credit(self):
        p = 2**900
        A, B, n = 22, 3*(11+10*p)+2, 7*(1+p)
        args = A, B, 15, 6, n
        plan = word_core(*args)
        self.assertTrue(plan.flip)
        self.assertEqual((plan.excess, plan.beta), (1, 1))
        self.assertGreater(plan.core.removed_periods, p//2)
        w = plan.core.width-1
        base = (Grid(0, 0, 2, 5, w//2, 1), Grid(0, 5, 5, 2, w//5, 1))
        out = restore_core(*args, base)
        self.assertEqual(sum(g.columns*g.rows for g in out), n)
        self.assertTrue(verify_grids(*args, out))
        self.assertTrue(verify_grids(*args, word_grids(*args)))
        self.assertFalse(verify_grids(A, B, 15, 6, n+1, out))
        for bad in (base[:1], base+base, (Grid(0, 0, 2, 5, w, 1),)):
            with self.assertRaises(ValueError):
                restore_core(*args, bad)

    def test_seven(self):
        for a, d, j in ((4, 2, 0), (5, 3, 2), (2**600+1, 2**300+7, 2**700)):
            b = a*d-1
            W, H = 3*b+1+a*b*j, 4*b+3
            n = 12*d+H*j
            self.assertEqual(W*H-n*a*b, b+3)
            for args in ((W, H, a, b), (7*H+1, 7*W+6, 7*b, 7*a)):
                g = two_turns(*args)
                self.assertEqual(len(g), 7)
                self.assertTrue(verify_grids(*args, n, g))
                self.assertFalse(verify_grids(*args, n+1, g))
            if a < 10:
                replay(self, W, H, a, b, n, two_turns(W, H, a, b))
        self.assertIsNone(two_turns(100, 101, 5, 17))

    def test_sample_bounds(self):
        for W, H, a, b, n, lower in (
                (251000497, 2507, 5, 502, 250700496, 1),
                (2641104118, 8249, 7, 1375, 2263529129, 2)):
            p = word_core(W, H, a, b, n)
            self.assertEqual((p.mu_floor, p.excess), (lower, 2))
            self.assertIsNone(word_core(W, H, a, b, n-1))
        # beta=1, m=5, F=7, D=3, e=2, positive short interval.
        b = 6*2**240+1
        W, H = (6*2**260+2)*b+3, 6*b+7
        n, rem = divmod(W*H-21-2*b, 6*b)
        self.assertEqual(rem, 0)
        p = word_core(W, H, 6, b, n)
        self.assertEqual((p.excess, p.mu_floor), (2, 1))


if __name__ == "__main__":
    unittest.main()
