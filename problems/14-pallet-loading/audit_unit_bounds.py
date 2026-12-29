"""Examples separating the sample estimate, exact count and number of grids."""

from fractions import Fraction as F
from itertools import product

from unit_obstacles import Grid, Region, estimate, verify


def sample_sign(m):
    xs = tuple(2 * i + F(t, 2) for i in range(m) for t in (-1, 0, 1, 2))
    for sign in (-1, 1):
        cells = set()
        grids = []
        for i, j in product(range(m), repeat=2):
            for l, r in product((1, 2), repeat=2):
                cells.add((4 * i + l, 4 * j + r))
            cells.add((4 * i, 4 * j + 2))
            cells.add((4 * i + 1 + int(sign > 0), 4 * j))
            grids.append(Grid(2 * i, 2 * j, 1, 1))
        p = Region(xs, xs, frozenset(cells))
        assert p.lines == 8 * m
        assert verify(p, m * m, grids)
        e = estimate(p)
        assert e.references == (1 + sign) * m * m and e.lower == 0 and e.upper >= m * m
        assert verify(p, 0, e.grids)


def passage(m):
    """Every occupied point has one of m^2 room footprints."""
    assert m >= 3
    rooms = [
        (3 * i, 3 * j, 3 * i + 1, 3 * j + 1) for i, j in product(range(m), repeat=2)
    ]
    links = [
        (3 * i + 1, 3 * j + F(1, 3), 3 * i + 3, 3 * j + F(2, 3))
        for i, j in product(range(m - 1), range(m))
    ]
    for j in range(m - 1):
        x = 3 * (m - 1) if j % 2 == 0 else 0
        links.append((x + F(1, 3), 3 * j + 1, x + F(2, 3), 3 * j + 3))
    rects = rooms + links
    xs = tuple(sorted({t for l, _, r, _ in rects for t in (l, r)}))
    ys = tuple(sorted({t for _, d, _, u in rects for t in (d, u)}))
    p = Region(
        xs,
        ys,
        frozenset(
            (i, j)
            for i, x in enumerate(xs[:-1])
            for j, y in enumerate(ys[:-1])
            if any(l <= x < r and d <= y < u for l, d, r, u in rects)
        ),
    )
    assert len(links) == m * m - 1 and p.lines == 6 * m + 4
    assert verify(p, m * m, [Grid(x, y, 1, 1) for x, y, _, _ in rooms])
    for l, d, r, u in links:
        assert (r - l, u - d) in ((F(1, 3), 2), (2, F(1, 3)))
    e = estimate(p)
    assert e.lower <= m * m <= e.upper


if __name__ == "__main__":
    for n in range(1, 10):
        sample_sign(n)
    for n in range(3, 10):
        passage(n)
    print("Eighteen examples of both error signs and seven connected passages passed")
