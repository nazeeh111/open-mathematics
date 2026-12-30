"""Finite replays of the unrestricted exclusion, physical layouts and bit reader."""

from bisect import bisect_left
from collections import Counter

import near_width as N


def splits(s, e, stats):
    q, m = 2 * s - 1, 3 * s - 1
    P = N.Edge(s, e).plan
    X = (P.a + 1 + s * e - P.t) // (q + s + 1)
    W, H, a, b, n = P.base - X - 1, P.height, P.a, P.b, P.count - 2
    assert H // a == m
    for v in range(H // b + 1):
        h = (H - v * b) // a
        assert h + v <= m and (h + v < m or h >= q)
    cols, rx = divmod(W, b)
    rows, ry = divmod(H, a)
    for v in range(n + 1):
        h = n - v
        D = m * W - h * b - v * a
        stats["splits"] += 1
        # At most h // q full columns in each spacing-b sample.
        required = (b - rx) * max(0, cols - h // q) + rx * max(0, cols + 1 - h // q)
        if D < required:
            continue
        # Each horizontal tile occupies b total width in a spacing-a row sample.
        short = (rows * W - h * b) // a
        long = ((rows + 1) * W - h * b) // a
        assert short * (a - ry) + long * ry < b * v, (s, e, v)
        stats["row exclusions"] += 1
    stats["exclusions"] += 1


def arithmetic(s, e, stats):
    E = N.Edge(s, e)
    P = E.plan
    q, m, t = E.q, 3 * s - 1, P.t
    X = (P.a + 1 + e * s - t) // (m + 1)
    assert X == E.X and X - 1 <= E.L <= X <= s - 2
    R, h, v = E.groups
    assert R + h + v == t - 2 and v >= 0 and R <= s + 1
    L = s - 1 - (2 + int(h > 0) + ((s + 1) * v + m - 1) // m)
    assert L == E.L
    if h:
        j = (s + 16) // 4
        assert 4 * j >= s + 13 and 4 * j <= 2 * s - 1
    k = int(s > 5)
    assert (t - 3) * (s - k + 1) <= (s - 1) * (q - 1)
    if k:
        assert (t - 3) * (k + 1) <= (s - 1) * (s - 3)
    z = X + 1
    D0 = P.a + 1 + e * s - m * z
    for w in range(4):
        for u in range(4 - w):
            assert (s + 1) * w + s * u > D0 + z or s * u + w < s * (s - 2)
    stats["arithmetic"] += 1
    stats["exact"] += int(X == L)


def endpoints(s, e, stats):
    E = N.Edge(s, e)
    P = E.plan
    code = str(e - 1)
    d = (2 * s + 2) // 3
    d += int(e == 1 and s % 3 == 0 and s >= 12)
    d -= int(e == 2 and s in (5, 8, 11))
    for x in (-s, -d, 1 - d, -1, 0, E.L, E.X, min(E.X + 1, s - 2), s - 2):
        key = P.base - x, P.height, P.a, P.b
        lo = P.count - int(x > -d) - int(x >= 0) - int(x > E.L)
        hi = P.count - int(x > -d) - int(x >= 0) - int(x > E.X)
        assert N.bounds(*key) == (lo, hi), (s, e, x)
        assert N.decide(*key, lo) == (True, code)
        assert N.decide(*key, hi + 1) == (False, None)
        if hi > lo:
            assert N.decide(*key, hi) is None
        assert not N.verify(*key, lo, str(2 - e))
        stats["endpoint pairs"] += 1
        if s.bit_length() >= 64:
            for i in (0, lo // 2, lo - 1):
                u, v, w, h = N.lookup(*key, lo, code, i)
                assert 0 <= u < u + w <= key[0] and 0 <= v < v + h <= key[1]
                assert {w, h} == {P.a, P.b}
                stats["large addresses"] += 1
    for width in (P.base - s + 1, P.base + s + 1):
        assert N.bounds(width, P.height, P.a, P.b) is None
    stats["width bits"] = max(P.base.bit_length(), stats["width bits"])
    stats["count bits"] = max(P.count.bit_length(), stats["count bits"])


def sweep(s, e, d, stats):
    E = N.Edge(s, e)
    P = E.plan
    width = P.base - (s - 2 if d == 3 else E.L)
    n = P.count - d
    data = width, P.height, P.a, P.b, n
    code = str(e - 1)
    if d == 3 and E.L == s - 2:
        return
    assert N.decide(*data) == (True, code)
    events = []
    upright = 0
    for i in range(n):
        x, y, w, h = N.lookup(*data, code, i)
        assert 0 <= x < x + w <= width and 0 <= y < y + h <= P.height
        assert (w, h) in ((P.a, P.b), (P.b, P.a))
        upright += int(w == P.a)
        events.append((y, 1, x, x + w, i))
        events.append((y + h, 0, x, x + w, i))
    assert n - upright == P.q * (P.q * P.t - d)
    active = []
    for _, start, left, right, i in sorted(events):
        item = left, right, i
        k = bisect_left(active, item)
        if start:
            if k:
                assert active[k - 1][1] <= left, (s, e, d, i, active[k - 1][2])
                stats["comparisons"] += 1
            if k < len(active):
                assert right <= active[k][0], (s, e, d, i, active[k][2])
                stats["comparisons"] += 1
            active.insert(k, item)
        else:
            assert active.pop(k) == item
    assert not active
    for i in (0, n // 2, n - 1):
        x, y, w, h = N.lookup(*data, code, i)
        assert N.lookup(
            P.height * 11 + 3, width * 11 + 8, 11 * P.b, 11 * P.a, i + 1, code, i
        ) == (11 * y, 11 * x, 11 * h, 11 * w)
        stats["transposed prefixes"] += 1
    for wrong in (True, 1, [], "00", "10", b"1", None):
        assert not N.verify(*data, wrong)
        stats["bad codes"] += 1
    for i in (-1, True, n, n + 1, None):
        try:
            N.lookup(*data, code, i)
        except IndexError:
            stats["bad indices"] += 1
        else:
            raise AssertionError(i)
    stats["addresses"] += n
    stats["boards"] += 1


def main():
    stats = Counter()
    for e in (1, 2):
        for s in range(5, 2001):
            arithmetic(s, e, stats)
            if s < 21:
                splits(s, e, stats)
            if s < 37:
                endpoints(s, e, stats)
        for s in (2**64 + 1, 2**127 + 5, 2**256, 2**1024 - 1):
            arithmetic(s, e, stats)
            endpoints(s, e, stats)
    print("Arithmetic and sampling", dict(stats))
    for s, e in ((5, 1), (5, 2), (6, 1), (8, 2), (11, 1), (17, 1), (18, 2)):
        for d in (2, 3):
            sweep(s, e, d, stats)
        print("Physical", s, e, stats["addresses"])
    print("Totals", dict(stats))


if __name__ == "__main__":
    main()
