"""Replay the finite-reduction examples using exact integer sign rows.

Use Python 3.10+ without optimization. The tests are independent of
the analytic bounds. No selection of examples proves a universal claim.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys

from local_check import matching, ordinary, tests

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from deflate import pair_from_quads, turyn, variants
from dyadicfilters.check import exhaustive

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def bits(row):
    return int("".join("1" if x < 0 else "0" for x in reversed(row)), 2)


def lags(n, x, y):
    """Exact ordinary sign sums, computing overlaps by XOR and bit count."""
    assert 0 <= x < (1 << n) and 0 <= y < (1 << n)
    for d in range(1, n):
        mask = (1 << (n - d)) - 1
        v = 2 * (
            n
            - d
            - ((x ^ (x >> d)) & mask).bit_count()
            - ((y ^ (y >> d)) & mask).bit_count()
        )
        if n <= 52:
            literal = sum(
                1 - 2 * (((w >> j) ^ (w >> (j + d))) & 1)
                for w in (x, y)
                for j in range(n - d)
            )
            assert v == literal
        if v:
            return False
    return True


def recover(n, x, y):
    """Peel all the zero stages at once, scaling only by common integers."""
    rows = [[1 - 2 * ((v >> i) & 1) for i in range(n)] for v in (x, y)]
    a, b = ([v * row[0] for v in row] for row in rows)
    c = [(i + j) // 2 for i, j in zip(a, b)]
    e = [(i - j) // 2 for i, j in zip(a, b)]
    stages = []
    while len(c) > 1:
        assert c[0] > 0 and e[-1] and not e[0]
        d = next(i for i, u in enumerate(e) if u)
        assert not any(c[-d:])
        t = F(e[d], c[0])
        p, q = t.numerator, t.denominator
        stages.append((d, t))
        c, e = (
            [q * u + p * v for u, v in zip(c[:-d], e[d:])],
            [q * v - p * u for u, v in zip(c[:-d], e[d:])],
        )
        g = gcd(*c, *e)
        c = [v // g for v in c]
        e = [v // g for v in e]
    assert c == [1] and e == [0] and sum(d for d, t in stages) == n - 1
    assert prod(1 + t * t for d, t in stages) == n
    return stages


def synthesize(stages):
    c, e, scale = [1], [0], 1
    for d, t in reversed(stages):
        assert d > 0 and t
        p, q = t.numerator, t.denominator
        c, e = (
            [q * u - p * v for u, v in zip(c, e)] + [0] * d,
            [0] * d + [p * u + q * v for u, v in zip(c, e)],
        )
        scale *= q
    assert all(abs(u) + abs(v) == scale for u, v in zip(c, e))
    return bits([u + v for u, v in zip(c, e)]), bits([u - v for u, v in zip(c, e)])


def prime_set(w):
    factors = set()
    for t in w:
        d = t.denominator
        p = 2
        while p * p <= d:
            if d % p == 0:
                factors.add(p)
            while d % p == 0:
                d //= p
            p += 1
        if d > 1:
            factors.add(d)
    return sorted(factors)


def blocks(stages, reverse, counts):
    delays = [d for d, t in stages]
    w = [t for d, t in stages[:-1]]
    assert abs(stages[-1][1]) == 1
    covered = set()
    for p in prime_set(w):
        arcs, trace = matching(w, delays[1:-1], p, reverse)
        for left, right in arcs:
            covered.update(range(left, right + 1))
        counts["divisions", p] += len(trace)
        if any(a[1] == b[0] for a, b in zip(arcs, arcs[1:])):
            counts["shared endpoints", p] += 1
    cuts = [i for i, t in enumerate(w) if abs(t) == 1 and i not in covered]
    A = {0}
    active = 0
    lengths = []
    for i, j in zip([-1] + cuts, cuts + [len(w)]):
        v = w[i + 1 : j]
        mat = ordinary(delays[i + 1 : j + 1], v)
        scale = prod(t.denominator for t in v)
        assert all(
            sum(abs(x) for x in entry) == scale and max(map(abs, entry)) == scale
            for entry in mat.values()
        )
        assert len(mat) == 2 * prod(1 + t * t for t in v)
        new = {x + y for x in A for y in mat}
        assert len(new) == len(A) * len(mat)
        A = new
        lengths.append(len(mat))
        # Pack each factor independently and check the original lag equations.
        col = [(a + b, c + d) for k, (a, b, c, d) in sorted(mat.items())]
        assert lags(
            len(mat), bits([a + b for a, b in col]), bits([a - b for a, b in col])
        )
        if v:
            assert any(abs(t) != 1 for t in v)
            active += len(v) + 1
    assert A == set(range(1 + sum(delays)))
    e = sum(abs(t) != 1 for t in w)
    assert active == 0 if e == 0 else active <= 10 * e - 4
    return tuple(lengths)


def small():
    ten = pair_from_quads("P P -P Q Q*".split())
    seed = pair_from_quads("P P P Q -P P P -Q -P P -P Q Q*".split())
    samples = {
        10: list(exhaustive(10)),
        20: list(exhaustive(20)),
        26: sorted(set(variants(seed, 26))),
    }
    assert [len(v) for v in samples.values()] == [32, 272, 64]
    for m, s, n, t in [
        (26, seed, 2, (0, 2)),
        (2, (0, 2), 26, seed),
        (10, ten, 10, ten),
        (10, ten, 26, seed),
        (26, seed, 10, ten),
        (26, seed, 26, seed),
    ]:
        samples.setdefault(m * n, []).append(turyn(s, t, m, n))
    counts = Counter()
    for n, pairs in samples.items():
        out = Counter()
        for x, y in pairs:
            assert lags(n, x, y)
            stages = recover(n, x, y)
            assert synthesize(stages) == tuple(
                v ^ ((1 << n) - 1) if v & 1 else v for v in (x, y)
            )
            e = sum(abs(t) != 1 for d, t in stages)
            if e <= 3:
                assert not (set(prime_set([t for d, t in stages])) - {2})
                assert n % 10**e == 0 and (n // 10**e).bit_count() == 1
            for reverse in [False, True]:
                out[blocks(stages, reverse, counts)] += 1
        x, y = pairs[0]
        assert not lags(n, x ^ 1, y)
        print(
            n,
            len(pairs),
            "ordered block sizes (two matching orders)",
            sorted(out.items()),
        )
    assert counts["shared endpoints", 37] > 0
    print("local events", sorted(counts.items()))


def short_cases():
    """Directly synthesize and peel test witnesses for each e and j."""

    def block(scale):
        return [(4 * scale, F(-1)), (scale, F(1, 2)), (scale, F(-1)), (3 * scale, F(1))]

    checked = 0
    for e, j in product(range(4), range(2)):
        stages = sum((block(10**i) for i in range(e)), [])
        if j:
            stages.append((10**e, F(1)))
        n = 2**j * 10**e
        x, y = synthesize(stages)
        assert lags(n, x, y) and recover(n, x, y) == stages
        checked += n - 1
    print("eight dyadic examples, lags checked", checked)
    for g in (9, 8):
        # Two size-ten blocks with g intervening binary digits.
        # The total number of active delays is eight.
        stages = block(1) + [(10 << i, F(1)) for i in range(g)] + block(10 << g)
        n = 100 << g
        x, y = synthesize(stages)
        assert lags(n, x, y)
        new = recover(n, x, y)
        assert new == stages and [t for _, t in new if abs(t) != 1] == [F(1, 2)] * 2
        print("gap", g, "length", n, "all lags and signed list checked")

    # A separate local test with cancellations on both sides of the gap.
    # This sparse matrix is not claimed to tile an interval.
    def sparse(g):
        steps = [(16 << g) + 3, 1, 1, 7]
        terms = {0}
        for d in steps:
            terms |= {x + d for x in terms}
        mat = ordinary(steps, [F(-1), F(1, 2), F(-1)])
        assert all(x % (16 << g) < 16 for x in mat)
        return mat, terms - set(mat)

    a, c = sparse(6)
    b, d = sparse(4)

    def relocate(i):
        return i % 1024 + (i // 1024) * 256

    assert c and {relocate(i): A for i, A in a.items()} == b
    assert {relocate(i) for i in c} == d
    print("canceled exponents", sorted(c), "to", sorted(d))


def reflected():
    """Expand L by coordinate paths, then form the full ordinary transpose product."""
    for r in range(7):
        for signs in product((-1, 1), repeat=r):
            paths = []
            for state in product((0, 1), repeat=r + 1):
                weight = prod(
                    1 if a == b else h * (a - b)
                    for a, b, h in zip(state, state[1:], signs)
                )
                paths.append((state, weight))
            entries = Counter()
            for (s, x), (t, y) in product(paths, repeat=2):
                if s[-1] == t[-1]:
                    mon = tuple(u + v for u, v in zip(s, t))
                    entries[mon, s[0], t[0]] += x * y
            nonzero = {mon for (mon, _, _), v in entries.items() if v}
            hist = Counter()
            for m in nonzero:
                a, b, c, d = (entries[m, i, j] for i, j in product((0, 1), repeat=2))
                assert b == c and bool(a) + bool(b) + bool(d) == 1
                hist[
                    "top" if a else "bottom" if d else "symmetric", abs(a + b + d)
                ] += 1
            assert len(nonzero) == [2, 6, 16, 44, 120, 328, 896][r]
            if r in (2, 3):
                assert [
                    hist[k, j] for k in ("top", "bottom", "symmetric") for j in (1, 2)
                ] == ([4, 2, 4, 2, 4, 0] if r == 2 else [8, 8, 8, 8, 8, 4])
        print("r", r, "sign lists", 2**r, "nonzero matrices", len(nonzero))


if __name__ == "__main__":
    tests()
    small()
    short_cases()
    reflected()
