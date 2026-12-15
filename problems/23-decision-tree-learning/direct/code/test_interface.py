"""A padded, balanced, exact-model test of the ordinary-tree decoder.

The comparator in this fixture is obtained using the known witness.
The learner response is deliberately constructed for the test. It can
have repeated questions, a dummy branch and a nonzero uniform error.
"""
from fractions import Fraction
from itertools import product
from unittest import TestCase

from extraction import decode, extract
from pointers import Oracle, run, size
from replay import small


def complement(t):
    if isinstance(t, int):
        return 1-t
    return t[0], complement(t[1]), complement(t[2])


def wrong_on_padding(t, first, count):
    """Compute t XOR the indicator that these count padding bits vanish."""
    out = complement(t)
    for i in range(first, first+count):
        out = (i, out, t)
    return out


def disagreement(a, b):
    """Integrate over the uniform cube exactly, retaining consistent paths."""
    todo = [(a, b, 0, 0)]
    total = 0
    while todo:
        s, t, mask, word = todo.pop()
        if isinstance(s, int) and isinstance(t, int):
            if s != t:
                total += Fraction(1, 1 << mask.bit_count())
            continue
        if isinstance(s, int):
            s, t = t, s
        i, left, right = s
        flag = 1 << i
        if mask & flag:
            todo.append((right if word & flag else left, t, mask, word))
        else:
            todo.extend(((left, t, mask | flag, word), (right, t, mask | flag, word | flag)))
    return total


def fixture():
    sat = small(True)
    raw = Oracle(sat.build(1), 2)
    z = raw.dim
    chi = raw.compile(sat.assignment(1))
    target = z, chi, complement(chi)
    # Pick n so the comparator and precision hypotheses really hold.
    k = max(size(target).bit_length(), raw.width+5)
    n = 1 << k
    high = n-1
    assert z+k+1 < high
    noisy = wrong_on_padding(target, z+1, k)
    # Both wrong-side children of the repeated tests are unreachable.
    hypothesis = high, (high, noisy, 1), (high, 0, noisy)
    K = 2 + size(hypothesis).bit_length()
    return sat, raw, target, hypothesis, K, n


class Interface(TestCase):
    def test_mq(self):
        sat, raw, target, t, K, n = fixture()
        self.assertLessEqual(size(target), n)
        self.assertLessEqual(4*size(t), 1 << K)
        self.assertGreaterEqual(n, 1 << (raw.width+5))
        self.assertEqual(disagreement(t, target), Fraction(1, n))
        self.assertEqual(disagreement(0, target), Fraction(1, 2))
        # Only the query source sees the public incidence, and the next
        # input uses the preceding label. This is not a proposed learner.
        query = 0
        trace = []
        for i in range(128):
            y = raw.balanced(query)
            self.assertEqual(run(target, query), y)
            trace.append(y)
            query = (query * 5 + 2*i + 1) % (1 << (raw.dim+1))
            query |= y << (n-1)
        self.assertEqual(set(trace), {0, 1})
        rows = extract(raw, t, n, K)
        self.assertIsNotNone(rows)
        self.assertFalse(raw.cover.missed(rows))
        self.assertEqual(decode(sat, rows, center_cap=1, limit=2,
                                word_cap=2, max_small=0), 1)

    def test_unsatisfiable(self):
        ins = small(False)
        raw = Oracle(ins.build(1), 2)
        for t in (0, 1, (0, 0, 1), (raw.dim, 0, 1), raw.compile(raw.cover.optimum())):
            rows = extract(raw, t, raw.dim+1, raw.dim+1)
            if rows is not None:
                self.assertIsNone(decode(ins, rows, center_cap=1, limit=2,
                                         word_cap=2, max_small=0))

    def test_confidence(self):
        # A literal fair-tape learner succeeds on three of four outcomes.
        # Both tapes must be for the SAME reduction draw.
        sat, raw, target, t, K, n = fixture()
        accept = []
        for h in (target, t, t, 1):
            rows = extract(raw, h, n, K)
            accept.append(rows is not None and
                          decode(sat, rows, center_cap=1, limit=2, word_cap=2, max_small=0) == 1)
        self.assertEqual(sum(a or b for a, b in product(accept, repeat=2)), 15)


if __name__ == "__main__":
    _, raw, target, t, K, n = fixture()
    print("n=s", n, "raw", raw.dim, "W", raw.width, "cap exponent", K)
    print("target leaves", size(target), "returned leaves", size(t))
    print("exact error", disagreement(t, target))
