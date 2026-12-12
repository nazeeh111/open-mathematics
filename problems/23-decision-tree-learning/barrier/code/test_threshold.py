"""Independent checks of the mean-depth threshold and the finite learner."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random
from unittest import TestCase

from reduction import evaluate, leaves
from threshold import learn, fixed_bias, _fit, _rank


def truth_families(n):
    """Enumerate sets of truth tables realizable with each leaf allowance."""
    full = (1 << (1 << n)) - 1
    bitsets = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    families = [set(), {0, full}]
    for s in range(2, (1 << n)+1):
        found = families[-1].copy()
        for i in range(1, s):
            for x, y in product(families[i], families[s-i]):
                found.update((x & ~m) | (y & m) for m in bitsets)
        families.append(found)
    return families


class ThresholdTests(TestCase):
    def test_size_and_projection(self):
        families = truth_families(3)
        self.assertEqual(len(families[-1]), 256)
        for f in range(256):
            s = next(i for i, family in enumerate(families) if f in family)
            h = learn(lambda x: f >> x & 1, 3, s, Fraction(1, 4), Random(23).getrandbits)
            self.assertLessEqual(leaves(h), s)
            self.assertEqual(sum(evaluate(h, x) << x for x in range(8)), f)
            for budget in range(1, 9):
                score, t = _fit((0, 1, 2), [f >> i & 1 for i in range(8)], 1, budget)
                self.assertEqual(score, min((f ^ y).bit_count() for y in families[budget]))
                self.assertLessEqual(leaves(t), budget)
                self.assertEqual(score, sum(evaluate(t, x) != (f >> x & 1) for x in range(8)))

    def test_weighted_cells(self):
        counts = (0, 4, 3, 5, 4, 1, 3, 2)
        for size, family in enumerate(truth_families(3)[1:], start=1):
            score, t = _fit((6, 1, 3), counts, 5, size)
            def error(g):
                return sum(5-v if (g >> i) & 1 else v for i, v in enumerate(counts))
            self.assertEqual(score, min(map(error, family)))
            word = sum(evaluate(t, (i & 1)*64 + (i & 2) + 2*(i & 4)) << i for i in range(8))
            self.assertEqual(score, error(word))
            self.assertLessEqual(leaves(t), size)

    def test_screen(self):
        mask = (1 << 8) | (1 << 47)
        def oracle(x):
            return (x & mask).bit_count() % 2
        self.assertEqual(_rank(oracle, 64, 48, [0, 15, 91]), (8, 47))
        self.assertEqual(_rank(oracle, 64, 1, [0, 15, 91]), (8,))
        self.assertEqual(learn(lambda _: 1, 0, 1, Fraction(1, 8), None), 1)
        with self.assertRaises(ValueError):
            learn(oracle, 3, 0, Fraction(1, 8), None)

    def test_bias_and_cost(self):
        for t in range(1, 5):
            w = Fraction(1, 1 << (t-1))
            for m in range(1, 1 << t, 2):
                for j in range(1, 4):
                    p = Fraction(1, 1 << j)
                    def parity(x):
                        return x.bit_count() & 1
                    n, f = fixed_bias(parity, 4, m, t, j)
                    self.assertEqual(n, 4+t-1+j)
                    total = 0
                    cost = 0
                    for x in range(1 << n):
                        label, tests = f(x, trace=True)
                        total += label
                        cost += tests
                    self.assertEqual(Fraction(total, 1 << n), Fraction(m, 1 << t))
                    self.assertEqual(Fraction(cost, 1 << n), 2+w+w*p)
                    for x in range(16):
                        self.assertEqual(f(x | ((1 << n)-16)), parity(x))
        with self.assertRaises(ValueError):
            fixed_bias(lambda _: 1, 4, 2, 2, 1)


@lru_cache(None)
def best_profile(n, f):
    """Optimal mean tree on a little-endian truth table, one profile per f."""
    if f in (0, (1 << (1 << n))-1):
        return ()
    choices = []
    for i in range(n):
        left = right = 0
        for x in range(1 << (n-1)):
            y = (x & ((1 << i)-1)) | ((x >> i) << (i+1))
            left |= ((f >> y) & 1) << x
            right |= ((f >> (y+(1 << i))) & 1) << x
        a, b = best_profile(n-1, left), best_profile(n-1, right)
        d = max(len(a), len(b))
        profile = (1,) + tuple(u+v for u, v in zip(a+(0,)*(d-len(a)), b+(0,)*(d-len(b))))
        choices.append((sum(v << (n-j) for j, v in enumerate(profile)), profile))
    return min(choices)[1]


def level_check(n=4):
    """Test dyadic lower levels and the tail inequalities in integer units."""
    end = (1 << (1 << n)) - 1
    balanced = below = equal = trials = 0
    for f in range(1, end):
        a = best_profile(n, f)
        count = f.bit_count()
        t = n-((count & -count).bit_length()-1)
        limit = (2 << n) + (2 << (n-t))
        baseline = tuple(1 if j < t else 2 for j in range(len(a)))
        if not all(x >= y for x, y in zip(a, baseline)):
            raise AssertionError((n, f, a, baseline))
        mean = sum(v << (n-j) for j, v in enumerate(a))
        excess = max(mean - limit, 0)
        balanced += t == 1
        below += mean < limit
        equal += mean == limit
        for k in range(n+1):
            mass = sum(a[j] << (n-j) for j in range(k, len(a)))
            unit = 1 << (n-k)
            if mass > excess + 4*unit or sum(a[:k])*unit > (2*k+4)*unit + excess:
                raise AssertionError((n, f, k, a, excess))
            trials += 1
    return dict(nonconstant=end-1, balanced=balanced, below=below, equal=equal, levels=trials)


if __name__ == "__main__":
    print(level_check())
