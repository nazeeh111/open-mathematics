"""Check Proposition 6.3 of least-waste.tex from the nine binary coefficients.

Use only endpoint intervals, including for the enlarged example.
A rectangle is (left, bottom, width, height). The region is specified
independently of the positive support.
"""

from collections import Counter
from itertools import product

T = ((0, 10), (5, 16), (6, 0), (6, 5), (11, 0), (11, 5), (11, 16), (17, 10), (17, 16))
CYCLE = (12, 17, 21, 25, 30, 26, 18, 14, 13)
TILING = (1, 2, 5, 7, 8, 11, 12, 14, 16, 19, 21, 22, 23, 26, 31, 32, 35, 37)
EXTRA = (17, 10, 5, 6)
ROWS = (
    (0, 6, ((6, 22),)),
    (6, 10, ((6, 12), (16, 22))),
    (10, 15, ((0, 28),)),
    (15, 16, ((0, 5), (6, 22), (23, 28))),
    (16, 21, ((0, 22), (23, 28))),
    (21, 22, ((5, 10), (23, 28))),
    (22, 27, ((5, 28),)),
)


def support():
    out = set()
    for x, y in T:
        for w, h in ((5, 6), (6, 5)):
            for i, j in product((0, h), (0, w)):
                out ^= {(x + i, y + j, w, h)}
    return sorted(out)


def check(a):
    def f(x):
        i, j = divmod(x, 5)
        return a * i + j

    def transform(r):
        x, y, w, h = r
        return f(x), f(y), f(x + w) - f(x), f(y + h) - f(y)

    raw = support()
    assert len(raw) == 38 and EXTRA not in raw
    S = list(map(transform, raw))
    G = [S[i] for i in TILING] + [transform(EXTRA)]
    region = [transform((l, y, r - l, t - y)) for y, t, row in ROWS for l, r in row]
    W, H = f(28), f(27)
    assert max(W, H) < a * (a + 1)
    assert len(set(S)) == 38 and set(G) - set(S) == {transform(EXTRA)}
    for group, mult in ((S, 2), (G, 1)):
        assert Counter(r[2:] for r in group) == {
            (a, a + 1): 8 * mult,
            (a + 1, a): 11 * mult,
        }
        for x, y, w, h in group:
            assert 0 <= x < x + w <= W and 0 <= y < y + h <= H

    # All three indicator sums are constant on each open cell of this subdivision.
    def intervals(axis):
        ends = sorted(
            {v for r in region + S + G for v in (r[axis], r[axis] + r[axis + 2])}
        )
        return list(zip(ends, ends[1:]))

    def count(group, i, j):
        return sum(x <= i < x + w and y <= j < y + h for x, y, w, h in group)

    area = 0
    for (i, p), (j, q) in product(intervals(0), intervals(1)):
        v = count(region, i, j)
        assert v <= 1 and count(S, i, j) == 2 * v and count(G, i, j) == v
        area += v * (p - i) * (q - j)
    assert area == 19 * a * (a + 1)

    assert len(CYCLE) == len(set(CYCLE)) and len(CYCLE) % 2 == 1
    for i, j in zip(CYCLE, CYCLE[1:] + CYCLE[:1]):
        x, y, w, h = S[i]
        u, v, s, t = S[j]
        assert max(x, u) < min(x + w, u + s) and max(y, v) < min(y + h, v + t)
    # Every cycle edge has exactly two incident placements at an interior point.
    # Selection from S alone would therefore alternate around an odd cycle.
    return area


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this audit")
    assert check(5) == 570
    for a in (6, 7, 19, 10 * (2**4096) ** 2):
        check(a)
    print(
        "PASS | 38 half-weights | 570 base cells | 9-cycle | tiling with 18 old + 1 new | 5 scales"
    )
