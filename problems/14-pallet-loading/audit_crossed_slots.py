"""Physical checks for the signed projection paper, with no optimization solver.

Use the existing project's cyclic.py for an extra flat-grid verification.
All object sweeps below inspect actual geometric edges, including all
hidden stacks. The signed check is performed on physical endpoints.
"""

from collections import Counter
from itertools import pairwise, product
from math import gcd
from random import Random

from cyclic import Grid, verify_grids

from crossed_slots import Slots


def sweep(z):
    plan = z.construction()
    W, H = plan.W, plan.H
    a, b = z.a, z.b
    objects = sorted(plan.objects())
    assert plan.cut(z.s) + z.T == W
    assert sum(w == h == 1 for x, y, w, h in objects) == z.k
    assert sum(w == z.T and h == z.p for x, y, w, h in objects) == z.savings
    for x, y, w, h in objects:
        assert 0 <= x < x + w <= W and 0 <= y < y + h <= H
        assert (w, h) == (1, 1) or (w % b == 0 and h % a == 0)
    xs = sorted({0, W, *[v for x, y, w, h in objects for v in (x, x + w)]})
    ys = sorted({0, H, *[v for x, y, w, h in objects for v in (y, y + h)]})
    cells = [[None] * (len(xs) - 1) for _ in range(len(ys) - 1)]
    # Fill each row of the edge subdivision by actual horizontal phases.
    for j, y in enumerate(ys[:-1]):
        right = 0
        for x, v, w, h in objects:
            if not v <= y < v + h:
                continue
            assert x >= right and (x - right) % a == 0
            for i in range(xs.index(right), xs.index(x)):
                cells[j][i] = right % a
            right = x + w
        assert (W - right) % a == 0
        for i in range(xs.index(right), len(xs) - 1):
            cells[j][i] = right % a
    area = 0
    for i, (x, r) in enumerate(pairwise(xs)):
        spans = []
        for j, (y, h) in enumerate(pairwise(ys)):
            phase = cells[j][i]
            if phase is None:
                continue
            if spans and spans[-1][1] == y and spans[-1][2] == phase:
                spans[-1] = (spans[-1][0], h, phase)
            else:
                spans.append((y, h, phase))
        assert all((h - y) % b == 0 for y, h, f in spans)
        height = H - sum(h - y for y, h, f in spans)
        for u in {x, (x + r - 1) // 2, r - 1}:
            value = plan.column(u)
            assert value == (area + height * (u - x), tuple(spans)), (
                z,
                u,
                spans,
                value,
            )
            assert plan.cut(plan._index(u)) <= u
            assert plan._index(u) == z.s or plan.cut(plan._index(u) + 1) > u
        area += (r - x) * height
    assert area == sum(w * h for x, y, w, h in objects)
    assert plan.column(W) == (area, ())
    assert plan.vertical_count(W) * z.p == W * H - area
    return len(xs) - 1


def add_rect(corners, x, y, u, v, weight):
    corners[x, y] += weight
    corners[u, v] += weight
    corners[x, v] -= weight
    corners[u, y] -= weight


def signed(z, packed, holes):
    # Subdivide the large grids on just the retained vertical boundaries.
    a, b, S, T = z.a, z.b, z.S, z.T
    pieces = []
    for x, y, w, h in z.construction().objects():
        if w == h == 1:
            continue
        if z.double:
            pieces.append((x, y, w, h))
            continue
        if w == T:
            heights = (
                [S, T - 1, S]
                if h == z.U
                else ([S, T - 1] if y % b == 0 else [T - 1, S])
            )
            assert sum(heights) == h
            for d in heights:
                pieces.append((x, y, w, d))
                y += d
        else:
            assert (w, h) == (S - 1, S)
            pieces.append((x, y, w, h))
    pieces.extend(g for g in packed if g[0] < z.construction().W and g[2:] == (a, b))
    pieces.extend((x, y, 1, 1) for x, y in holes)

    def project(t, mod, offset, j, period):
        u, r = divmod(t, mod)
        assert r in {0, 1}
        return u + (period * j - offset) * r

    weights = Counter()
    for i, j in product(range(2), repeat=2):
        corners = Counter()
        for x, y, w, h in [*pieces, (0, 0, z.construction().W, z.H)]:
            l, r = (project(X, a, z.D, i, b) for X in (x, x + w))
            d, t = (project(Y, b, z.E, j, a) for Y in (y, y + h))
            add_rect(corners, l, d, r, t, -1 if h == z.H else 1)
            if w % b == 0 and h % a == 0:
                assert l == r or d == t or (r - l, t - d) == (b, a)
                weights[i, j] += int(l < r and d < t)
        assert not any(corners.values())
    assert weights[1, 0] == z.s + 1 and weights[1, 1] == z.threshold + 3


def full(z):
    assert z.floor_fits is True
    tiles = [tuple(z.tile_at(i)) for i in range(1, z.n + 1)]
    mask = (1 << z.W) - 1
    rows = [0] * z.H
    for x, y, w, h in tiles:
        assert (w, h) in {(z.a, z.b), (z.b, z.a)}
        assert 0 <= x <= z.W - w and 0 <= y <= z.H - h
        row = ((1 << w) - 1) << x
        for j in range(y, y + h):
            assert not rows[j] & row
            rows[j] |= row
    holes = []
    for y, row in enumerate(rows):
        left = mask ^ row
        while left:
            n = left & -left
            left -= n
            holes.append((n.bit_length() - 1, y))
    assert len(holes) == z.k
    assert sorted((x % z.a, y % z.a) for x, y in holes) == [(0, j) for j in range(z.k)]
    assert sorted((x % z.b, y % z.b) for x, y in holes) == [(j, 0) for j in range(z.k)]
    signed(z, tiles, holes)
    flat = []
    for w, h in ((z.a, z.b), (z.b, z.a)):
        indices = {(x, y) for x, y, u, v in tiles if (w, h) == (u, v)}
        while indices:
            x, y = min(indices)
            cols = 1
            while (x + cols * w, y) in indices:
                cols += 1
            count = 1
            while all((x + i * w, y + count * h) in indices for i in range(cols)):
                count += 1
            indices.difference_update(
                (x + i * w, y + j * h) for i in range(cols) for j in range(count)
            )
            flat.append(Grid(x, y, w, h, cols, count))
    assert verify_grids(z.W, z.H, z.a, z.b, z.n, flat)
    print(
        "physical board",
        z.W,
        z.H,
        "tiles",
        z.n,
        "vacancies",
        len(holes),
        "grids",
        len(flat),
        flush=True,
    )


def main():
    stats = Counter()
    rng = Random(811)
    for a in range(3, 28):
        for b in range(3, 28):
            if gcd(a, b) > 1 or 2 * pow(a, -1, b) >= b:
                continue
            for k in range(1, min(a, b) - 1):
                base = Slots(a, b, k, 0)
                stats["requests"] += 1
                if not base.row_test:
                    stats["row failures"] += 1
                    continue
                if base.v < base.B:
                    stats["first range"] += 1
                elif base.necessary == base.threshold:
                    stats["added tall range"] += 1
                if base.double:
                    stats["fourteen"] += 1
                    continue
                if not base.savings and rng.randrange(6):
                    continue
                z = Slots(a, b, k, base.threshold)
                stats["sweeps"] += 1
                stats["column intervals"] += sweep(z)
                stats["saved periods"] += z.savings
                p = z.construction()
                stats["zero bar chains"] += sum(
                    p.bounds(j)[0] > p.bounds(j)[1] for j in range(1, z.s + 1)
                )
    print("edge audit", dict(stats), flush=True)
    for params in [
        (7, 9, 4, 3),
        (13, 18, 7, 5),
        (13, 18, 9, 6),
        (18, 23, 14, 9),
        (19, 27, 15, 11),
        (5, 7, 3, 2),
        (9, 11, 7, 4),
        (13, 18, 6, 3),
        (25, 36, 14, 5),
    ]:
        full(Slots(*params))


if __name__ == "__main__":
    main()
