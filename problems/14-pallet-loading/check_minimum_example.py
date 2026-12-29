"""Verify a strict all-pairs gap for a 13 by 10 board, with 2 by 3 tiles.

No dependencies or enumeration over real parameters. Subdivide the edge
lemma's rectangles further at every integral sum on every edge. The two
supports are checked by direct evaluation of every feasible wall profile.
"""

from fractions import Fraction as Q
from itertools import combinations, pairwise, product

W, H, a, b = 13, 10, 2, 3
K, L = (W // b) * (H // a), (W // a) * (H // b)


def profiles(D, unit, other):
    return [
        (i, j)
        for j in range(D // other + 1)
        for i in range((D - other * j) // unit + 1)
    ]


def support(P, t):
    return max(i + j * t for i, j in P)


def bends(P):
    result = {Q(0)}
    for (i, j), (u, v) in combinations(P, 2):
        if j == v:
            continue
        t = Q(i - u, v - j)
        if t > 0 and support(P, t) == i + j * t:
            result.add(t)
    return sorted(result)


def barnes(x, y):
    r, s = x - int(x), y - int(y)
    return x * y - min(r * s, (1 - r) * (1 - s))


def candidates(unit, other):
    X, Y = profiles(W, unit, other), profiles(H, unit, other)
    zx, wy = bends(X), bends(Y)
    corners = set(product(zx[1:], wy[1:]))
    result = set(corners)
    for P, Qwall, times, other_times, reverse in (
        (X, Y, zx, wy, False),
        (Y, X, wy, zx, True),
    ):
        for t in times[1:]:
            for low, high in pairwise(other_times):
                l = support(P, t) + support(Qwall, low)
                h = support(P, t) + support(Qwall, high)
                for j in range(int(l) + 1, int(h) + 1):
                    if j < h:
                        u = low + (high - low) * (j - l) / (h - l)
                        result.add((u, t) if reverse else (t, u))
    print(
        "unit",
        unit,
        "corner count",
        len(corners),
        "extra edge probes",
        sorted(result - corners),
    )
    for z, w in sorted(result):
        r = barnes(support(X, z), support(Y, w))
        yield (z, w), ((z, w, r) if unit == a else (w, z, r))


def ok(rows, point):
    k, l = point
    return all(z * k + w * l <= r for z, w, r in rows)


def main():
    by_short = dict(candidates(a, b))
    by_long = dict(candidates(b, a))
    assert len(by_short) == len(by_long) == 9
    rows = [*by_short.values(), *by_long.values(), (1, 0, K), (0, 1, L)]
    test3 = [(1, 2, 36), (2, 2, 43), (4, 3, 80)]
    test2 = [(1, 2, 36), (11, 10, 227)]
    ratios = [(1, Q(1, 2)), (Q(2, 3), Q(2, 3)), (Q(1, 2), Q(2, 3))]
    for point, (h, v, c) in zip(ratios, test3):
        z, w, r = by_long[point]
        assert (h / z) == (v / w) == (c / r) > 0
    vertices = [(0, 18), (6, 15), (17, 4), (20, 0)]
    assert all(ok(rows, p) for p in vertices)
    supp = [(1, 2, 36), (1, 1, 21), (4, 3, 80)]
    obstacles = [(1, 18), (9, 13), (18, 3)]
    for x, y in obstacles:
        assert x <= K and y <= L and not ok(rows, (x, y))
    for p, q in combinations(obstacles, 2):
        mid = tuple(Q(x + y, 2) for x, y in zip(p, q))
        assert ok(rows, mid)
        assert ok(supp, mid) == (p == obstacles[0])
        print("pair", p, q, "midpoint", mid, "integer hull", ok(supp, mid))
    count = 0
    for p in product(range(K + 2), range(L + 2)):
        assert ok(rows, p) == ok(test3, p) == ok(supp, p) == ok(test2, p)
        count += ok(rows, p)
    assert not ok(test2, (K + 1, 0)) and not ok(test2, (0, L + 1))
    print(
        "passing integer splits",
        count,
        "all three modular rows and both linear rows agree",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not suppress assertions")
    main()
