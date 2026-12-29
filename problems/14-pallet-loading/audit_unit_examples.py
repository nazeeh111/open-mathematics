"""Reproduce the manuscript examples using exact arithmetic."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, product
from pathlib import Path

from audit_unit_fronts import dissect
from audit_unit_frozen import test
from audit_unit_pallet import run as check_odd_family
from audit_unit_regions import mark, normalize, points, separate
from test_unit_obstacles import frame, rooms
from unit_obstacles import Grid, verify


def first():
    p = rooms(3)
    assert verify(p, 15, (Grid(0, 0, 3, 3), Grid(1, 3, 2, 3)))
    assert verify(p, 18, (Grid(0, 0, 3, 3), Grid(F(2, 3), 3, 3, 3)))
    p = frame()
    # Scaled inset (all values are in sixteenths).
    X = [16 * x for x in p.xs]
    Y = [16 * y for y in p.ys]
    marks = set()
    retained = set()
    for i, j in p.cells:
        L = 120 if j == 1 and i == 2 else 0
        D = 100 if i == 1 and j == 2 else 0
        for x, y in product(range(L + 13, 200, 16), range(D + 13, 152, 16)):
            if X[i] < x < X[i + 1] and Y[j] < y < Y[j + 1]:
                marks.add((x, y))
                if min(abs(x - c) for c in X) > 16 or min(abs(y - c) for c in Y) > 16:
                    retained.add((x, y))
    assert len(marks) == 99 and len(retained) == 67
    assert verify(
        p, 67, [Grid(F(x - 13, 16), F(y - 13, 16), 1, 1) for x, y in retained]
    )
    optimum = [
        Grid(F(1, 2), F(1, 4), 12, 3),
        Grid(F(1, 2), F(25, 4), 12, 3),
        Grid(F(1, 2), F(13, 4), 4, 3),
        Grid(F(15, 2), F(13, 4), 5, 3),
    ]
    assert verify(p, 99, optimum)
    lattice = [
        (x, y)
        for x, y in product(range(12, 200, 16), range(12, 152, 16))
        if not (72 < x < 120 and 52 < y < 100)
    ]
    assert len(lattice) == 99
    print("First figures: 15 vs 18 squares, 99 marks, 67 retained, exact 99")


def overlap():
    a = ((25, 125, 90), (160, 260, 190), (275, 375, 290))
    b = ((76, 176, 130), (209, 309, 230))
    for strip in (a, b):
        assert all(r - l == 100 and l < t < r for l, r, t in strip)
        assert all(
            m - n == 100 and 0 <= p - q < 100
            for (_, q, n), (p, _, m) in pairwise(strip)
        )
    links = [
        (max(x, u), min(y, v))
        for (x, y, _), (u, v, _) in product(a, b)
        if x < v and u < y
    ]
    assert links == [(76, 125), (160, 176), (209, 260), (275, 309)]
    print("Vertical intervals: all four positive overlaps, both sample lists")


def check_minimum(X, Y, side, free, tiles, target):
    """Prove the count and tie break for examples filling all floor bins.

    Each half-open bin of side length 'side' holds at most one start.
    When all bins are occupied, x offsets are nondecreasing along each row
    and y offsets up each column, so each is bounded by the far-wall slack.
    Integral starts suffice by the contacts lemma in drawing units.
    """
    nx, dx = divmod(X[-1] - X[0], side)
    ny, dy = divmod(Y[-1] - Y[0], side)
    assert len(tiles) == nx * ny and separate(tiles, side) <= free
    assert normalize(tiles, side, free) == tiles
    assert sum(x + y for x, y in tiles) == target
    options = {}
    for i, j in product(range(nx), range(ny)):
        left = X[0] + i * side
        bottom = Y[0] + j * side
        options[i, j] = {
            (x, y)
            for x in range(left, left + dx + 1)
            for y in range(bottom, bottom + dy + 1)
            if all(p in free for p in product(range(x, x + side), range(y, y + side)))
        }
    neighbors = {
        (i, j): [
            k
            for k in product(range(i - 1, i + 2), range(j - 1, j + 2))
            if k in options and k != (i, j)
        ]
        for i, j in options
    }

    def cheaper(domain, pending, bound):
        # A neighbor needs at least one choice disjoint on one of four sides.
        while pending:
            key = pending.pop()
            xs, ys = zip(*domain[key])
            lo, hi, bot, top = min(xs), max(xs), min(ys), max(ys)
            for k in neighbors[key]:
                new = {
                    (x, y)
                    for x, y in domain[k]
                    if max(x - lo, hi - x, y - bot, top - y) >= side
                }
                if not new:
                    return False
                if len(new) < len(domain[k]):
                    domain[k] = new
                    pending.add(k)

        # The independently cheapest starts give a lower bound. A conflict
        # forces a branch. Distant bins cannot conflict.
        starts = {k: min(v, key=lambda p: (sum(p), p)) for k, v in domain.items()}
        if sum(map(sum, starts.values())) >= bound:
            return False
        for k, (x, y) in starts.items():
            for l in neighbors[k]:
                u, v = starts[l]
                if max(abs(x - u), abs(y - v)) >= side:
                    continue
                for a in (k, l):
                    levels = {q for _, q in domain[a]}
                    if len(levels) > 1:
                        low = min(levels)
                        bottom = {p for p in domain[a] if p[1] == low}
                        return any(
                            cheaper(domain | {a: subset}, {a}, bound)
                            for subset in (bottom, domain[a] - bottom)
                        )
                # At fixed heights, the leftmost starts of two neighboring
                # bins are compatible after the support test above.
                raise AssertionError("Conflict between fixed-height bins")
        return True

    assert not cheaper(options.copy(), set(options), target)
    assert cheaper(options.copy(), set(options), target + 1)


def contact():
    region = set(product(range(18), range(26)))
    for x, y, r, t in ((0, 0, 5, 2), (0, 8, 2, 11), (16, 0, 18, 3)):
        region.difference_update(product(range(x, r), range(y, t)))
    tiles = [
        (4 * i + 2 * int(j in {1, 2} or (j == 3 and i >= 2)), 4 * j + 2 * int(i <= 1))
        for i, j in product(range(4), range(6))
    ]
    label = {
        (15, 23): (6, 10),
        (15, 31): (4, 14),
        (23, 23): (10, 8),
        (23, 31): (10, 12),
    }
    Y = (0, 2, 3, 8, 11, 23, 26)
    check_minimum((0, 18), Y, 4, region, tiles, 428)
    for X in ((0, 2, 5, 15, 16, 18), (0, 2, 5, 7, 15, 16, 18)):
        s = Counter()
        cells, _ = points(X, Y, region, 4, s)
        slots, _, raw = mark(X, Y, 4, cells, tiles, s)
        A, B, *_ = cells[X.index(15) - 1, Y.index(11)]
        assert A == [15, 23] and B == [23, 31, 39]
        for k, value in label.items():
            if 7 in X and k == (15, 23):
                assert slots[k] is None
            else:
                assert raw[k] == value
        U = [[slots[p, q][0] if slots[p, q] else None for q in B] for p in A]
        V = [[slots[p, q][1] if slots[p, q] else None for p in A] for q in B]
        assert U == [[None if 7 in X else 5, 1, 1], [5, 5, 1]]
        assert V == [[None if 7 in X else 5, 1], [5, 1], [5, 1]]
        dissect(U, V, s)
        assert s["charged"] == s["positive_step"] == int(7 not in X)
    print(
        "Blocker below, 24 squares, minimum sum 428, one upward step before refinement"
    )


def downward():
    # The lower extension puts the vertical marks in the required phase.
    X = (0, 1, 3, 4, 14, 19)
    Y = (-1, 0, 2, 3, 15, 19, 26)
    free = set(product(range(19), range(26)))
    for l, b, r, t in ((0, 0, 3, 3), (14, 0, 19, 2), (0, 15, 1, 19)):
        free.difference_update(product(range(l, r), range(b, t)))
    free.update(product(range(4, 14), [-1]))
    tiles = [
        (
            4 * i + 3 * (j == 0) + (j in (3, 4) or (j == 2 and i >= 2)),
            4 * j + 2 * (i >= 2) - (i == 1 and j == 0),
        )
        for i, j in product(range(4), range(6))
    ]
    check_minimum(X, Y, 4, free, tiles, 429)
    stats = Counter()
    cells, _ = points(X, Y, free, 4, stats)
    slots, _, raw = mark(X, Y, 4, cells, tiles, stats)
    P, Q, *_ = cells[X.index(4), Y.index(3)]
    assert P == [15, 23] and Q == [13, 21, 29]
    assert raw[15, 29] == (5, 12) and raw[23, 21] == (9, 10)
    U = [[slots[x, y][0] for y in Q] for x in P]
    V = [[slots[x, y][1] for x in P] for y in Q]
    assert U == [[1, 1, 3], [1, 3, 3]] and V == [[3, 7]] * 3
    dissect(U, V, stats)
    assert stats["charged"] == stats["negative_step"] == 1
    print("Blocker above, 24 squares, minimum sum 429, one downward step")


def exchanged_roles():
    # One horizontal and one vertical rise charge the same two paths.
    holes = (
        (0, 0, 15, 1),
        (16, 0, 23, 2),
        (81, 0, 95, 4),
        (0, 33, 10, 36),
        (73, 32, 95, 35),
        (0, 128, 7, 129),
        (0, 129, 8, 144),
        (0, 177, 15, 179),
        (0, 178, 23, 179),
    )
    X = sorted({x for l, _, r, _ in holes for x in (l, r)})
    Y = sorted({y for _, b, _, t in holes for y in (b, t)})
    free = set(product(range(95), range(179)))
    for l, b, r, t in holes:
        free.difference_update(product(range(l, r), range(b, t)))
    shifts = {
        1: (0, 10, 10, 10, 10),
        2: (10,) * 5,
        6: (0, 7, 8, 8, 8),
        7: (7, 8, 8, 8, 8),
        8: (8,) * 5,
    }
    heights = [(1,) * 11, (2,) * 11, (0,) * 3 + (2,) * 3 + (3,) * 5]
    heights.extend([(0, 0) + (3,) * 9] * 2)
    tiles = [
        (16 * i + shifts.get(j, (0,) * 5)[i], 16 * j + heights[i][j])
        for i, j in product(range(5), range(11))
    ]
    check_minimum(X, Y, 16, free, tiles, 6468)
    stats = Counter()
    cells, _ = points(X, Y, free, 16, stats)
    slots, _, raw = mark(X, Y, 16, cells, tiles, stats)
    P, Q, *_ = cells[X.index(23), Y.index(36)]
    assert P == [63, 95, 127] and Q == [95, 127, 159, 191, 223, 255]
    assert raw[P[1], Q[4]] == (40, 99)
    assert raw[P[0], Q[5]] == (24, 114) and raw[P[2], Q[3]] == (48, 83)
    U = [[slots[x, y][0] if slots[x, y] else None for y in Q] for x in P]
    V = [[slots[x, y][1] if slots[x, y] else None for x in P] for y in Q]
    # Check both displayed matrices against the physical starts, top row first.
    tex = Path(__file__).with_name("unit-obstacles.tex").read_text()
    for name, rows in (("u", list(zip(*U))), ("v", V)):
        body = r"\\".join("&".join(map(str, row)) for row in rows[:-4:-1])
        matrix = "32" + name + r"=\begin{pmatrix}" + body + r"\end{pmatrix}"
        assert matrix in "".join(tex.split())
    dissect(U, V, stats)
    assert stats["charged"] == 2 and stats["pairs_in_both_sweeps"] == 1
    print("55 squares, minimum sum 6468, one path pair charged once in each sweep")


def partition():
    a = ["1111222211", "1111222211", "1111112211", "1133331111", "1133331111"]
    runs = []
    for row in a:
        edge = (
            [0]
            + [k + 1 for k, (x, y) in enumerate(pairwise(row)) if x != y]
            + [len(row)]
        )
        runs.append({(l, r, row[l]) for l, r in pairwise(edge)})
    assert sum(len(r - s) for r, s in zip(runs, [set()] + runs)) == 8
    marks = set()
    for i, j in product(range(11), range(6)):

        def value(x, y):
            return a[y][x] if 0 <= x < 10 and 0 <= y < 5 else "@"

        lo, hi = value(i - 1, j - 1), value(i, j - 1)
        up, ne = value(i - 1, j), value(i, j)
        if (lo != hi or up != ne) and (lo != up or hi != ne):
            marks.add((i, j))
    assert marks == {
        (0, 0),
        (4, 0),
        (8, 0),
        (10, 0),
        (4, 2),
        (6, 2),
        (2, 3),
        (6, 3),
        (8, 3),
        (0, 5),
        (2, 5),
        (6, 5),
        (10, 5),
    }
    print("Row sweep: 13 marked vertices and 8 rectangles")


if __name__ == "__main__":
    first()
    overlap()
    contact()
    downward()
    exchanged_roles()
    partition()
    assert test(6, [(0, 4), (0, 4), (1, 6), (2, 6), (2, 6)], Counter(), True) == (4, 6)
    print("Frozen grids: four original squares, six free vertical tiles")
    check_odd_family()
