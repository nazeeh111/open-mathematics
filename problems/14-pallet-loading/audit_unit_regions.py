"""Exact finite checks of the canonical replacement with orthogonal obstacles.

The common square side s is integral. Division by s gives rational instances.
Reference coordinates are doubled, so sampling uses odd integers.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import pairwise, product
from random import Random

from audit_unit_fronts import dissect
from unit_obstacles import Grid, Region, decode, encode, estimate, verify


def components(seq):
    return sum(x and not y for x, y in zip(seq, [False] + list(seq)))


def separate(tiles, s):
    seen = set()
    for x, y in tiles:
        cells = set(product(range(x, x + s), range(y, y + s)))
        assert seen.isdisjoint(cells)
        seen.update(cells)
    return seen


def normalize(tiles, s, free):
    tiles = list(tiles)
    cells = separate(tiles, s)
    assert cells <= free
    while True:
        stable = True
        for i, (x, y) in enumerate(tiles):
            z, w = x, y
            cells.difference_update(product(range(x, x + s), range(y, y + s)))
            while all(
                (z - 1, k) in free and (z - 1, k) not in cells for k in range(w, w + s)
            ):
                z -= 1
            while all(
                (k, w - 1) in free and (k, w - 1) not in cells for k in range(z, z + s)
            ):
                w -= 1
            if (z, w) != (x, y):
                stable = False
                tiles[i] = z, w
            cells.update(product(range(z, z + s), range(w, w + s)))
        if stable:
            return tiles


def small_optimum(W, H, s, free):
    starts = {}
    mask = sum(1 << (y * W + x) for x, y in free)
    for x, y in free:
        if x + s <= W and y + s <= H:
            starts[y * W + x] = sum(
                1 << (v * W + u) for u, v in product(range(x, x + s), range(y, y + s))
            )

    @cache
    def solve(left):
        if not left:
            return ()
        i = (left & -left).bit_length() - 1
        available = starts.get(i, 0)
        alt = solve(left ^ (1 << i))
        if available and left & available == available:
            take = ((i % W, i // W),) + solve(left ^ available)
            if (len(take), -sum(x + y for x, y in take)) > (
                len(alt),
                -sum(x + y for x, y in alt),
            ):
                return take
        return alt

    return solve(mask)


def samples(X, Y, free, s):
    """Horizontal component, abscissa, first x of the associated square."""
    horizontal = {}
    for j, (low, _) in enumerate(pairwise(Y)):
        left = None
        for i, (l, r) in enumerate(pairwise(X)):
            if (l, low) not in free:
                left = None
                continue
            if left is None:
                left = l
            horizontal[i, j] = (
                left,
                [2 * t - 1 for t in range(left + s, r + 1, s) if t > l],
            )
    return horizontal


def points(X, Y, free, s, stats):
    P = samples(X, Y, free, s)
    Q = samples(Y, X, {(y, x) for x, y in free}, s)
    assert set(P) == {(j, i) for i, j in Q}
    cells = {}
    base = []
    for i, j in P:
        L, A = P[i, j]
        D, B = Q[j, i]
        cells[i, j] = (A, B, L, D)
        for x, y in product(A, B):
            if (
                min(x - 2 * X[i], 2 * X[i + 1] - x) > 2 * s
                or min(y - 2 * Y[j], 2 * Y[j + 1] - y) > 2 * s
            ):
                base.append(((x + 1) // 2 - s, (y + 1) // 2 - s))
    assert separate(base, s) <= free
    stats["base"] += len(base)
    return cells, base


def mark(X, Y, s, cells, tiles, stats):
    grid = {(x, y): None for A, B, _, _ in cells.values() for x, y in product(A, B)}
    special = []
    pointdata = {}
    for x, y in tiles:
        assert any((x - c) % s == 0 for c in X)
        assert any((y - c) % s == 0 for c in Y)
        if any(x <= z <= x + s for z in X) and any(y <= z <= y + s for z in Y):
            special.append((x, y))
            continue
        marks = [
            (u, v)
            for u in range(2 * x + 1, 2 * (x + s), 2)
            for v in range(2 * y + 1, 2 * (y + s), 2)
            if (u, v) in grid
        ]
        assert len(marks) == 1, (x, y, marks)
        u, v = marks[0]
        assert grid[u, v] is None
        grid[u, v] = 2 * (x + s) - u, 2 * (y + s) - v
        pointdata[u, v] = (x, y)
    assert len(special) <= 4 * len(X) * len(Y)
    stats["special"] += len(special)
    stats["assigned"] += len(pointdata)
    stats["omitted"] += len(grid) - len(pointdata)
    stats["references"] += len(grid)
    return grid, special, pointdata


def check_runs(X, Y, s, cells, grid, stats):
    del X
    grouped = {}
    for (i, j), (A, B, L, _) in cells.items():
        group = grouped.setdefault((j, L), [])
        group.extend((p, B, i) for p in A)
    for (j, _), cols in grouped.items():
        cols.sort()
        lo, hi = 2 * Y[j], 2 * Y[j + 1]
        thresholds = {
            grid[p, q][0] for p, B, _ in cols for q in B if grid[p, q] is not None
        }
        for threshold in thresholds:
            prev = None
            for p, B, i in cols:
                high = [bool(grid[p, q] and grid[p, q][0] >= threshold) for q in B]
                holes = sum(grid[p, q] is None for q in B)
                # Coordinates are doubled. Each end meets at most three marks.
                assert sum(q - lo <= 6 * s for q in B) <= 3
                assert sum(hi - q <= 6 * s for q in B) <= 3
                outer = sum(min(q - lo, hi - q) <= 6 * s for q in B)
                assert outer <= 6
                for r, q in enumerate(B):
                    if grid[p, q] is None:
                        continue
                    if min(q - lo, hi - q) <= 6 * s:
                        continue
                    if prev is None:
                        assert not any(
                            t != r
                            and grid[p, w]
                            and min(w - lo, hi - w) > 6 * s
                            and grid[p, w][0] != grid[p, q][0]
                            for t, w in enumerate(B)
                        )
                    else:
                        u, C, _, old, _ = prev
                        assert p - u == 2 * s
                        required = any(
                            abs(w + grid[u, w][1] - q - grid[p, q][1]) < 2 * s
                            for t, w in enumerate(C)
                            if old[t]
                        )
                        assert high[r] == required
                        stats["interior_tests"] += 1
                if prev is not None:
                    u, C, h, old, oldholes = prev
                    if h == i:
                        assert C == B
                        for r, q in enumerate(B):
                            if old[r] and grid[p, q]:
                                assert high[r]
                            if (
                                0 < r < len(B) - 1
                                and high[r]
                                and not any(old[r - 1 : r + 2])
                            ):
                                assert any(grid[u, w] is None for w in B[r - 1 : r + 2])
                        ext = sum(
                            high[r] and not old[r]
                            for r in ({0, len(B) - 1} if B else set())
                        )
                        assert (
                            components(high)
                            <= components(old) + holes + 3 * oldholes + ext
                        )
                        stats["same"] += 1
                    else:
                        assert components(high) <= components(old) + holes + outer
                        stats["seams"] += 1
                        stats["changed_lists"] += C != B
                        stats["six_outer_marks"] += outer == 6
                prev = p, B, i, high, holes


def check(W, H, s, holes, stats, exact=False):
    full = set(product(range(W), range(H)))
    X = {0, W}
    Y = {0, H}
    for x, y, u, v in holes:
        X.update([x, u])
        Y.update([y, v])
        full.difference_update(product(range(x, u), range(y, v)))
    X, Y = sorted(X), sorted(Y)
    cells, base = points(X, Y, full, s, stats)
    if exact:
        initial = small_optimum(W, H, s, full)
        assert len(initial) >= len(base)
        stats["optima"] += 1
    else:
        initial = base
    tiles = normalize(initial, s, full)
    grid, special, raw = mark(X, Y, s, cells, tiles, stats)
    check_runs(X, Y, s, cells, grid, stats)
    trans = {(y, x): ((v[1], v[0]) if v else None) for (x, y), v in grid.items()}
    check_runs(
        Y,
        X,
        s,
        {(j, i): (B, A, D, L) for (i, j), (A, B, L, D) in cells.items()},
        trans,
        stats,
    )
    region = Region(
        tuple(Fraction(x, s) for x in X),
        tuple(Fraction(y, s) for y in Y),
        frozenset(cells),
    )
    outer = estimate(region)
    assert outer.references == len(grid)
    assert outer.lower == len(base)
    assert outer.lower <= len(tiles) <= outer.upper
    assert verify(region, outer.lower, outer.grids)
    assert not verify(region, outer.lower + 1, outer.grids)
    assert len(grid) - len(raw) <= 4 * len(cells) + 4 * len(X) * len(Y)
    reconstructed = list(special)
    candidate = [Grid(Fraction(x, s), Fraction(y, s), 1, 1) for x, y in special]
    for A, B, _, _ in cells.values():
        if not A or not B:
            continue
        Xs = [[grid[p, q][0] if grid[p, q] else None for q in B] for p in A]
        Ys = [[grid[p, q][1] if grid[p, q] else None for p in A] for q in B]
        for i, j, w, d in dissect(Xs, Ys, stats):
            x, y = raw[A[i], B[j]]
            reconstructed.extend(
                (x + m * s, y + n * s) for m, n in product(range(w), range(d))
            )
            candidate.append(Grid(Fraction(x, s), Fraction(y, s), w, d))
    assert sorted(reconstructed) == sorted(tiles)
    assert separate(reconstructed, s) <= full
    assert verify(region, len(tiles), candidate)
    stats["grids"] += len(candidate)
    code = encode(region, candidate)
    final = decode(region, code)
    assert verify(region, len(tiles), final)
    if exact:
        assert sum(g.count for g in final) == len(tiles)
    if final:
        assert not verify(region, 0, final + (final[0],))
    stats["instances"] += 1


def crossing_test():
    stats = Counter()
    rng = Random(11296)
    for _ in range(540):
        s = rng.randint(2, 13)
        M = rng.randint(4, 24)
        N = rng.randint(4, 25)
        v = [2 * rng.randrange(s) + 1 for _ in range(M)]
        Y = [v for _ in range(N)]
        X = [[2 * rng.randrange(s) + 1 for _ in range(N)]]
        for a, b in pairwise(v):
            sign = (a > b) - (a < b)
            u = X[-1]
            X.append(
                [
                    max(u[j], u[j - sign]) if 0 <= j - sign < N else u[j]
                    for j in range(N)
                ]
            )
        for i in range(M - 1):
            for j in range(N):
                for m in (j - 1, j, j + 1):
                    if 0 <= m < N and X[i][j] > X[i + 1][m]:
                        assert abs((j - m) * 2 * s + Y[j][i] - Y[m][i + 1]) >= 2 * s
        dissect(X, Y, stats)
        dissect(Y, X, stats)
        X = [list(col) for col in X]
        Y = [list(row) for row in Y]
        for _ in range(1 + M * N // 40):
            i, j = rng.randrange(M), rng.randrange(N)
            X[i][j] = Y[j][i] = None
        dissect(X, Y, stats)
        dissect(Y, X, stats)
    print("Threshold fronts on dense synthetic arrays", dict(stats), flush=True)


def geometric():
    rng = Random(223409)
    stats = Counter(rises=0, charged=0)
    for i in range(640):
        exact = i < 400
        W, H = (
            (rng.randint(4, 10), rng.randint(4, 11))
            if exact
            else (rng.randint(30, 80), rng.randint(30, 80))
        )
        holes = []
        for _ in range(rng.randint(0, 6)):
            x = rng.randint(0, W - 1)
            y = rng.randint(0, H - 1)
            holes.append((x, y, rng.randint(x + 1, W), rng.randint(y + 1, H)))
        side = rng.choice([2, 3, 4, 5, 7]) if exact else rng.randint(2, 8)
        check(W, H, side, holes, stats, exact)
    print("Orthogonal regions, integer geometry", dict(stats), flush=True)


if __name__ == "__main__":
    crossing_test()
    geometric()
