"""Check the sampled bounds, every row in selected layouts, and binary addressing."""

from bisect import bisect_left
from collections import Counter

from near_width import Edge

import consecutive_width as C


def thresholds(P, d):
    s, m = P.s, P.s + P.q
    # Last x for which the two raw row-sample capacities can still meet.
    return (d * P.a - (s + 1) * P.t) // (m + 1)


def splits(P, d, X, stats):
    # Enumerate the small quotient and residue range isolated by sampling,
    # then apply the original sample bounds with no derived row inequality.
    W, H, a, b = P.base - X - 1, P.height, P.a, P.b
    q, t, m = P.q, P.t, P.q + P.s
    count = P.count - d
    cols, dx = divmod(W, b)
    rows, dy = divmod(H, a)
    D0 = m * W - q * q * t * b - (count - q * q * t) * a
    assert D0 < a - 1
    limit = (D0 + X + 1) // P.s
    for w in range(limit + 1):
        for u in range(limit + 1 - w):
            k = q * (q * t - w) + u
            v = count - k
            if v < 0 or k < 0:
                continue
            D = m * W - k * b - v * a
            low = (b - dx) * max(0, cols - k // q) + dx * max(0, cols + 1 - k // q)
            stats["candidate splits"] += 1
            if D < low:
                continue
            hits = (a - dy) * ((rows * W - k * b) // a)
            hits += dy * (((rows + 1) * W - k * b) // a)
            assert hits < v * b, (P.s, t, d, w, u)
            stats["column survivors"] += 1
    stats["sample systems"] += 1


def arithmetic(s, e, d, stats):
    P = Edge(s, e).plan
    q, m, t = P.q, s + P.q, P.t
    D = (3 * s - 2) // 7
    G = C.Series(s, e, d)
    z, j, E, L = G.layout
    X, prev = thresholds(P, d), thresholds(P, d - 1)
    assert G.X == X and 0 <= 3 * (X - L) < s + 6
    assert 4 * (L - prev) >= s
    k, h = divmod(d, 3)
    v = t - d
    assert 4 * (k + 1) <= s + 1
    assert z == 4 * k + h * (s + 1)
    assert 0 <= j <= s and 0 <= z - j <= q
    if j:
        assert v * (j + 1) <= E * z
    assert v * (s - j + 1) <= (E + s + 1) * (m - z)
    end = (4 * k - 1) * P.b
    if h:
        end = (4 * k + (h - 1) * (s + 1)) * P.a + s * P.b
    assert end <= z * P.a + j * (P.b - P.a)
    if d <= D:
        x = X + 1
        assert t + 2 * x <= s * (s - d)
        assert d * P.a - t * s - m * x < t + x < s * q
    stats["thresholds"] += 1


def endpoints(s, e, d, stats):
    P = Edge(s, e).plan
    G = C.Series(s, e, d)
    D = (3 * s - 2) // 7
    bit = str(e - 1)
    for x in sorted({thresholds(P, d - 1) + 1, G.L, G.X}):
        key = P.base - x, P.height, P.a, P.b
        hi = P.count - d
        lo = hi - (x > G.L)
        assert C.bounds(*key) == (lo, hi)
        assert C.decide(*key, lo) == (True, bit)
        assert C.decide(*key, hi + 1) == (False, None)
        assert not C.verify(*key, lo, str(2 - e))
        if hi != lo:
            assert C.decide(*key, hi) is None
        stats["endpoint pairs"] += 1
        if s.bit_length() >= 64:
            for i in (0, d - 1, lo // 3, lo - 1):
                u, v, w, h = C.lookup(*key, lo, bit, i)
                assert 0 <= u < u + w <= key[0] and 0 <= v < v + h <= key[1]
                assert {w, h} == {P.a, P.b}
                stats["large addresses"] += 1
    if d == D:
        assert C.bounds(P.base - G.X - 1, P.height, P.a, P.b) is None
    stats["width bits"] = max(P.base.bit_length(), stats["width bits"])
    stats["count bits"] = max(P.count.bit_length(), stats["count bits"])


def sweep(s, e, d, stats):
    P = Edge(s, e).plan
    q, m = P.q, P.q + s
    D = (3 * s - 2) // 7
    group = C.Series(s, e, d)
    x = group.L if d <= D else thresholds(P, D)
    W, H, a, b, count = P.base - x, P.height, P.a, P.b, P.count - d
    code = str(e - 1)
    data = W, H, a, b, count
    assert C.decide(*data) == (True, code)
    events = []

    def piece(u, v, w, h, index):
        assert 0 <= u < u + w <= W and 0 <= v < v + h <= H
        events.append((v, 1, u, u + w, index))
        events.append((v + h, 0, u, u + w, index))

    def get(i):
        stats["raw addresses"] += 1
        return C.lookup(*data, code, i)

    pos = d * (m - 1)
    for i in range(pos):
        u, v, w, h = get(i)
        assert (u, v, w, h) == ((i % d) * a, (i // d) * b, a, b)
        piece(u, v, w, h, i)
    z, j, _, _ = group.layout
    Y = z * a + j * (b - a)
    for lanes, low, high, short, long, small in (
        (d, 0, H, q, s, True),
        (P.t - d, 0, Y, z - j, j, False),
        (P.t - d, Y, H, q - z + j, s - j, False),
    ):
        for lane in range(lanes):
            height = low
            nlong = 0
            for row in range(short + long):
                u, v, w, h = get(pos)
                assert v == height and (w, h) in ((a, b), (b, a))
                cells = q + int(w == a) - int(small)
                for col in (cells // 2, cells - 1):
                    assert get(pos + col) == (u + col * w, v, w, h)
                piece(u, v, w * cells, h, pos)
                pos += cells
                height += h
                nlong += int(w == a)
                stats["packets"] += 1
            assert nlong == long and height == high
    assert pos == count
    active = []
    for _, start, u, end, i in sorted(events):
        key = u, end, i
        loc = bisect_left(active, key)
        if start:
            if loc:
                assert active[loc - 1][1] <= u, (s, e, d, i, active[loc - 1][2])
            if loc < len(active):
                assert end <= active[loc][0], (s, e, d, i, active[loc][2])
            active.insert(loc, key)
        else:
            assert active.pop(loc) == key
    assert not active
    for i in (0, count // 2, count - 1):
        u, v, w, h = get(i)
        assert C.lookup(
            7 * H + 1, 7 * W + 5, 7 * b, 7 * a, i + 1, code, i
        ) == (7 * v, 7 * u, 7 * h, 7 * w)
        stats["transposed prefixes"] += 1
    for bad in ([], {}, None, "", "00", 1, b"1", True):
        assert not C.verify(*data, bad)
        stats["bad codes"] += 1
    for i in (-1, count, True, 2.5, None):
        try:
            C.lookup(*data, code, i)
        except IndexError:
            stats["bad indices"] += 1
        else:
            raise AssertionError(i)
    stats["boards"] += 1
    stats["represented tiles"] += count


def main():
    stats = Counter()
    for e in (1, 2):
        for s in (*range(64, 201), 2**64 + 1, 2**127, 2**257 + 13, 2**1024 - 1):
            D = (3 * s - 2) // 7
            losses = range(3, D + 2) if s < 201 else (3, 4, 5, D - 1, D, D + 1)
            for d in losses:
                arithmetic(s, e, d, stats)
                if d <= D and (s <= 74 or s > 200):
                    endpoints(s, e, d, stats)
                if d <= D and s <= 67:
                    P = Edge(s, e).plan
                    splits(P, d, thresholds(P, d), stats)
    print("Sample and threshold checks", dict(stats))
    for s, e, d in ((64, 1, 4), (64, 2, 5), (64, 1, 6), (64, 2, 28), (67, 1, 27)):
        sweep(s, e, d, stats)
        print("Physical", s, e, d, stats["packets"])
    print("Totals", dict(stats))


if __name__ == "__main__":
    main()
