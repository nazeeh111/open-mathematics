"""A symmetric quarter-weight certificate for the k=4 crossed family.

All boxes are (left, bottom, width, height). A copy stands for a quarter
of each tile in its grid. Reflections include multiplicity. The three
sequences returned by witness are H grids, vacancies and V grids.
"""

from collections import Counter
from itertools import pairwise
from math import gcd

from crossed_slots import Slots

# First row at the bottom, first column at the left.
TABLE = (
    (3, 2, 3, 2, 1, 1, 1, 0),
    (2, 1, 2, 1, 0, 2, 2, 1),
    (1, 0, 1, 0, 0, 2, 3, 2),
    (1, 0, 1, 0, 0, 1, 2, 1),
    (1, 0, 1, 0, 0, 0, 1, 0),
    (0, 0, 0, 0, 1, 0, 1, 1),
    (1, 1, 0, 0, 0, 0, 0, 0),
)


def reflections(terms, W, H):
    return [
        (X, Y, w, h)
        for x, y, w, h in terms
        for X in (x, W - x - w)
        for Y in (y, H - y - h)
    ]


def witness(a=7, b=9):
    if gcd(a, b) != 1 or min(a, b) <= 5:
        raise ValueError("coprime tile lengths above five required")
    z = Slots(a, b, 4, 2)
    A, E, S, T, p, W, H = z.A, z.E, z.S, z.T, z.p, z.W, z.H
    t = a - 2 * E
    if not 0 < 2 * t < E:
        raise ValueError("the family requires 0<2(a-2E)<E")
    R = b * t
    assert (W, H) == (2 * p + 3 * S + 1, p + S + 2 * R)
    bars = [
        *((0, y, T, S) for y in (0, R, 2 * R)),
        (0, S + R, T, T - 1),
        (3 * S - p, 0, T, p),
        (3 * S, 0, T, p),
        *((T, y, S - 1, S) for y in (0, T)),
        *((T + S, y, S - 1, S) for y in (2 * R, T)),
        (T + 2 * S, R, S - 1, S),
    ]
    holes = [(x, y, 1, 1) for x in (p, p + S) for y in (T, T + R)]
    xs = (0, 3 * A - b, b, 3 * A, b + A, b + 2 * A, b + 3 * A, 2 * b + A, b + 4 * A)
    ys = (0, t, 2 * t, E + t, E + 2 * t, a, a + t, a + 2 * t)
    grids = [
        (x * a, y * b, (r - x) * a, (u - y) * b)
        for j, (y, u) in enumerate(pairwise(ys))
        for i, (x, r) in enumerate(pairwise(xs))
        for _ in range(TABLE[j][i])
    ]
    return (
        z,
        *(reflections(items, W, H) for items in (bars, holes, grids)),
    )


def audit(a=7, b=9, *, expand=False):
    z, bars, holes, grids = witness(a, b)
    W, H = z.W, z.H
    assert z.floor_fits is False and z.threshold == 3
    corner = Counter()
    count = Counter()
    for typ, terms in [("H", bars), ("C", holes), ("V", grids), ("B", [(0, 0, W, H)])]:
        for x, y, w, h in terms:
            assert 0 <= x < x + w <= W and 0 <= y < y + h <= H
            c = -4 if typ == "B" else 1
            corner[x, y] += c
            corner[x + w, y] -= c
            corner[x, y + h] -= c
            corner[x + w, y + h] += c
            if typ == "C":
                assert w == h == 1
            if typ in ("H", "V"):
                u, v = (b, a) if typ == "H" else (a, b)
                assert w % u == h % v == 0
                count[typ] += (w // u) * (h // v)
    assert not any(corner.values())
    assert sum(count.values()) == 4 * z.n
    assert all(v % 4 == 0 for v in count.values())
    if expand:
        loads = [[0] * W for _ in range(H)]
        placements = Counter()
        for items, u, v in [(grids, a, b), (bars, b, a)]:
            for x, y, w, h in items:
                for i in range(x, x + w, u):
                    for j in range(y, y + h, v):
                        placements[i, j, u, v] += 1
        for (x, y, w, h), m in placements.items():
            for j in range(y, y + h):
                for i in range(x, x + w):
                    loads[j][i] += m
        assert Counter(v for row in loads for v in row) == {3: 16, 4: W * H - 16}
        assert all(loads[y][x] == 3 for x, y, _, _ in holes)
    return z.n, count["H"] // 4, count["V"] // 4


if __name__ == "__main__":
    for e in [3, 4, 5, 7, 16, 127, 2**1024]:
        result = audit(2 * e + 1, 2 * e + 3, expand=e < 7)
        print(
            "E",
            e if e < 1000 else "2^1024",
            "optimum and split",
            result if e < 1000 else "verified",
        )
    count = 0
    for a0 in range(6, 100):
        for b0 in range(6, 100):
            if gcd(a0, b0) != 1:
                continue
            num = (a0 * pow(a0, -1, b0) - 1) // b0
            if 0 < 2 * (a0 - 2 * num) < num:
                audit(a0, b0)
                count += 1
    print("verified all", count, "admissible ordered pairs below 100")
