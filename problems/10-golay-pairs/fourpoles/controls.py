"""Check the local second-order calculation and the cut rule against exact words."""

from collections import Counter
from fractions import Fraction as F
from math import prod
from pathlib import Path
import sys

from intervals import arcs, layouts
from mirrors import odd, valuation, column, bound

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from deflate import pair_from_quads, turyn, variants
from rational_lattice import extract


def signed_column(w, gaps, modulus=0):
    return column(tuple((x.numerator, x.denominator) for x in w), gaps, modulus)


def test_row(n, pair):
    a, b = ([1 - 2 * ((x >> j) & 1) for j in range(n)] for x in pair)
    for lag in range(1, n):
        assert sum(a[j] * a[j + lag] + b[j] * b[j + lag] for j in range(n - lag)) == 0
    raw = extract(a, b)
    loc = [i for i, x in enumerate(raw) if x]
    w = tuple(raw[j] for j in loc)
    d = tuple(y - x for x, y in zip(loc, loc[1:]))
    assert prod(1 + x * x for x in w) == n
    # Check the real sign rows after the full product, including the initial delay.
    p, q = signed_column(w, d)
    scale = prod(x.denominator for x in w)
    for j in range(n):
        x, y = p.get(j, 0), q.get(j - loc[0] - 1, 0)
        assert (x + y, x - y) == (scale * a[j] * a[0], scale * b[j] * b[0])
    marks = [i for i, t in enumerate(w) if (t.numerator * t.denominator) % 2]
    order = sum(valuation(t.denominator, 2) for t in w)
    chosen = []
    for _ in range(order):
        for j, (l, r) in enumerate(zip(marks, marks[1:])):
            size = 1 + sum(l < x < y < r for x, y, h in chosen)
            if not any(signed_column(w[l : r + 1], d[l:r], 2**size)):
                chosen.append((l, r, size))
                del marks[j : j + 2]
                break
        else:
            raise AssertionError("No divisible consecutive pair")
    assert len(marks) == valuation(n, 2)
    # Regard everything from first to last exception as one protected piece.
    exc = [j for j, t in enumerate(w) if abs(t) != 1]
    assert exc
    L, R = exc[0], exc[-1]
    core = tuple(map(abs, w[L : R + 1]))
    den = odd(prod(t.denominator for t in core))
    assert not any(signed_column(w[L : R + 1], d[L:R], den))
    region = set(range(L, R)) | {j for x, y, h in chosen for j in range(x, y)}
    l, r = min(region), max(region) + 1
    assert region == set(range(l, r))
    desired = tuple(map(abs, w[l : r + 1]))
    assert desired[0] == desired[-1] == 1
    intervals = {(x - l, y - l, h) for x, y, h in chosen}
    seq = tuple((x.numerator, x.denominator) for x in w[l : r + 1])
    for word, _, _, required, wt in layouts(core, (), (), ()):
        if word != desired:
            continue
        for eq, trace in arcs(word, required, wt):
            if set(trace) != intervals:
                continue
            steps = d[l:r]
            assert all(sum(a * b for a, b in zip(t, steps)) == 0 for t in eq)
            assert bound(seq, [(0, len(seq) - 1)], steps, wt)
            c, e = column(seq, steps)
            assert len(c) + len(e) == wt
            assert {abs(x) for v in (c, e) for x in v.values()} == {
                prod(y for x, y in seq)
            }
            return len(intervals), wt
    raise AssertionError("actual factor omitted")


def local_tests():
    # A primitive gap with p=5, s=2, t=8, U=W=D, V=D R(1) D.
    # Identity below is the first column of the cleared matrix modulo 25.
    gap = (F(2), F(1, 5), F(1), F(3, 5), F(8))
    p, q = signed_column(gap, [1] * 4, 25)
    assert p == {} and q == {2: 15}
    assert not any(signed_column((F(2), *gap, F(-2)), [1] * 6, 25))
    assert any(signed_column((F(2), *gap, F(-2)), [1] * 5 + [2], 25))
    assert any(signed_column((F(2), *gap, F(2)), [1] * 6, 25))
    # Exact ordinary reflection matters at second order.
    a = (F(7), F(1), F(1, 25), F(-1), F(-7))
    b = (*a[:3], F(4), a[-1])
    assert not any(signed_column(a, [1] * 4, 25))
    assert not any(signed_column(b, [1] * 4, 5))
    assert any(signed_column(b, [1] * 4, 25))
    print("order two: exact reflection and three perturbations checked")


if __name__ == "__main__":
    local_tests()
    seed = pair_from_quads("P P P Q -P P P -Q -P P -P Q Q*".split())
    ten = pair_from_quads("P P -P Q Q*".split())
    examples = {
        10: sorted(set(variants(ten, 10))),
        26: sorted(set(variants(seed, 26))),
        52: [turyn(seed, (0, 2), 26, 2), turyn((0, 2), seed, 2, 26)],
        100: [turyn(ten, ten, 10, 10)],
        676: [turyn(seed, seed, 26, 26)],
    }
    for n, rows in examples.items():
        tally = Counter(test_row(n, p) for p in rows)
        print(n, len(rows), sorted(tally.items()), flush=True)
