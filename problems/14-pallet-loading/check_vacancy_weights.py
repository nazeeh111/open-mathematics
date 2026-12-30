"""Exact primal and dual checks on the figures and the one-unit relaxation.

For each cell either supply a tiling omitting it, or, on the area promise,
certify that it cannot have a positive deficit in any fractional packing of
total mass n. All masses in the tests have exact integer or rational data.
"""

import re
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")
HERE = Path(__file__).resolve().parent
stats = Counter()


def cells(x, y, w, h):
    return frozenset(product(range(x, x + w), range(y, y + h)))


def figures():
    tex = (HERE / "weighted-vacancy.tex").read_text()
    sections = tex.split(r"\begin{figure}")[1:]
    assert len(sections) == 3
    layouts = []
    for fig in sections:
        for block in fig.split(r"\end{figure}")[0].split(r"\begin{scope}")[1:]:
            records = re.findall(r"\\tiles" + r"\{(\d+)\}" * 6, block)
            if not records:
                continue
            W = int(re.search(r"\\rim\{(\d+)\}", block)[1])
            z = tuple(map(int, re.search(r"\\hole\{(\d+)\}\{(\d+)\}", block).groups()))
            tiles = []
            for record in records:
                x, y, w, h, c, r = map(int, record)
                tiles.extend(
                    (x + w * i, y + h * j, w, h) for i in range(c) for j in range(r)
                )
            expected = (1, 3) if W == 4 else (2, 3)
            assert all(tuple(sorted(t[2:])) == expected for t in tiles)
            load = Counter(u for t in tiles for u in cells(*t))
            assert load == Counter(cells(0, 0, W, W) - {z})
            layouts.append((W, z, tiles))
            print("Figure tiling:", W, z, len(records), "grids", len(tiles), "tiles")
    assert [(W, z, len(T)) for W, z, T in layouts] == [
        (4, (0, 0), 5),
        (4, (0, 0), 5),
        (7, (3, 3), 8),
        (11, (5, 5), 20),
    ]
    mixture = Counter()
    horizontal = 0
    for (_, _, tiling), weight in zip(layouts[:2], [Fraction(2, 3), Fraction(1, 3)]):
        for t in tiling:
            for c in cells(*t):
                mixture[c] += weight
            if t[2] > t[3]:
                horizontal += weight
    assert mixture == Counter(cells(0, 0, 4, 4) - {(0, 0)}) and horizontal == 2
    print("Exact fractional bar example has horizontal mass", horizontal)
    scaled = Counter(u for t in layouts[3][2] for u in cells(*(2 * i for i in t)))
    empty = cells(0, 0, 23, 22) - set(scaled)
    assert empty == cells(10, 10, 2, 2) | cells(22, 0, 1, 22) and len(empty) == 26


def legal(W, H, a, b):
    return [
        cells(x, y, w, h)
        for (w, h) in {(a, b), (b, a)}
        for x, y in product(range(W - w + 1), range(H - h + 1))
    ]


def exact_holes(W, H, places):
    """Direct tiling search, independent of the margin test."""
    n = W * H
    starts = [[] for _ in range(n)]
    for p in places:
        u = sum(1 << (y * W + x) for x, y in p)
        starts[(u & -u).bit_length() - 1].append(u)

    @cache
    def visit(s):
        if not s:
            return True
        return any(
            (s & p) == p and visit(s ^ p) for p in starts[(s & -s).bit_length() - 1]
        )

    ans = {(i % W, i // W) for i in range(n) if visit((1 << n) - 1 - (1 << i))}
    visit.cache_clear()
    return ans


def witness(W, H, a, b, z):
    """Find a tiling by testing every two-band cut on the four rectangles."""
    x, y = z
    arms = (
        (0, 0, x + 1, y),
        (x + 1, 0, W - x - 1, y + 1),
        (x, y + 1, W - x, H - y - 1),
        (0, y, x, H - y),
    )
    ans = []
    grids = 0
    for X, Y, w, h in arms:
        if not w or not h:
            continue
        cuts = ([(0, 0, k, h), (k, 0, w - k, h)] for k in range(w + 1))
        bands = ([(0, 0, w, k), (0, k, w, h - k)] for k in range(h + 1))
        for pair in [*cuts, *bands]:
            found = []
            for dx, dy, u, v in pair:
                if u * v == 0:
                    continue
                dims = next(
                    ((r, s) for r, s in [(a, b), (b, a)] if u % r == 0 and v % s == 0),
                    None,
                )
                if dims is None:
                    break
                r, s = dims
                found.append(
                    [
                        (X + dx + i, Y + dy + j, r, s)
                        for i, j in product(range(0, u, r), range(0, v, s))
                    ]
                )
            else:
                grids += len(found)
                for grid in found:
                    ans.extend(grid)
                break
        else:
            raise AssertionError((W, H, a, b, z, (X, Y, w, h)))
    assert grids <= 8
    load = Counter(v for tile in ans for v in cells(*tile))
    assert load == Counter(cells(0, 0, W, H) - {z})
    return ans


def real_test():
    """Two shifted real tilings have weights one half, with an implicit vacancy."""
    P = []
    for z, dx, dy in [
        ((2, 2), Fraction(1, 3), Fraction(2, 5)),
        ((5, 5), Fraction(3, 7), Fraction(1, 4)),
    ]:
        for x, y, w, h in witness(11, 11, 2, 3, z):
            P.append((2 * x + dx, 2 * y + dy, 2 * w, 2 * h))
    assert len(P) == 40
    assert all(
        0 < x < x + w < 23 and 0 < y < y + h < 23 and {w, h} == {4, 6}
        for x, y, w, h in P
    )
    xs = sorted({0, 23} | {i for x, _, w, _ in P for i in (x, x + w)})
    ys = sorted({0, 23} | {j for _, y, _, h in P for j in (y, y + h)})
    for i, j in product(xs[:-1], ys[:-1]):
        assert sum(x <= i < x + w and y <= j < y + h for x, y, w, h in P) <= 2
    rounded = Counter(
        v for x, y, w, h in P for v in cells(x // 2, y // 2, w // 2, h // 2)
    )
    assert all(
        rounded[z] == 2 - int(z in [(2, 2), (5, 5)]) for z in cells(0, 0, 11, 11)
    )
    print(
        "Rational shift test covered",
        (len(xs) - 1) * (len(ys) - 1),
        "atoms. Two half-deficits after scaling and flooring.",
    )


def invalid_residue(m, W, H, z):
    """Find a mixed difference excluding z whenever the sign test fails."""
    u, v = W % m, H % m
    r, s = z[0] % m, z[1] % m
    if (u, v, r, s) in ((1, 1, 0, 0), (m - 1, m - 1, m - 1, m - 1)):
        return None
    if u == 0 or v == 0:
        return False
    for i, j, k, l in product(range(u), range(v), range(u, m), range(v, m)):
        if (r, s) not in ((i, j), (k, l)):
            return i, j, k, l
    raise AssertionError("Missing mixed difference")


def verify(W, H, a, b):
    area = W * H
    n, rem = divmod(area - 1, a * b)
    if rem or n == 0:
        return
    stats["boards"] += 1
    B = cells(0, 0, W, H)
    places = legal(W, H, a, b)
    direct = W <= 9 and H <= 9
    true = exact_holes(W, H, places) if direct else set()
    stats["direct boards"] += direct
    if not places:
        assert not true
        stats["empty placement lists"] += 1
        return
    g = gcd(a, b)
    if g > 1:
        # Every occupied row has balanced residue totals. A least frequent
        # column class supplies a strict upper bound on placement mass.
        y = {z: int(z[0] % g == g - 1) for z in B}
        cost = a * b // g
        assert sum(y.values()) < cost * n
        assert all(sum(y[v] for v in p) == cost for p in places)
        assert not true
        stats["strict gcd certificates"] += 1
        return

    @cache
    def residue_map(z):
        for m in (a, b):
            if m == 1:
                continue
            diff = invalid_residue(m, W, H, z)
            if diff is not None:
                i, j, k, l = diff
                return {
                    v: 1
                    - ((v[0] % m == i) - (v[0] % m == k))
                    * ((v[1] % m == j) - (v[1] % m == l))
                    for v in B
                }
        return None

    for z in B:
        y = residue_map(z)
        denom = a * b
        if y is not None:
            stats["residue maps"] += 1
        elif min(a, b) > 1 and (z[0] in (0, W - 1) or z[1] in (0, H - 1)):
            dx, dy = next(
                (i, j)
                for i, j in ((0, 1), (0, -1), (1, 0), (-1, 0))
                if (z[0] - i, z[1] - j) not in B
            )
            inward = (z[0] + dx, z[1] + dy)
            flanks = [v for s in (-1, 1) if (v := (z[0] + s * dy, z[1] + s * dx)) in B]
            contacts = [(v[0] + dx, v[1] + dy) for v in flanks]
            # The edge inequality plus a residue map for each neighbor
            # gives a nonnegative dual solution positive at z.
            plus = Counter([z, *contacts])
            minus = Counter([inward, *flanks])
            maps = [residue_map(v) for v in minus]
            assert all(maps)
            y = {v: plus[v] - minus[v] + sum(m[v] for m in maps) for v in B}
            denom *= len(maps)
            stats["boundary maps"] += 1
        else:
            assert not direct or z in true, (W, H, a, b, z)
            assert len(witness(W, H, a, b, z)) == n
            true.add(z)
            stats["positive sites"] += 1
            continue
        assert z not in true, (W, H, a, b, z)
        assert min(y.values()) >= 0 and y[z] > 0 and sum(y.values()) == denom * n
        assert all(sum(y[v] for v in p) >= denom for p in places)
        stats["placement inequalities"] += len(places)
    residue_map.cache_clear()
    if len(true) > 1:
        stats["multiple compatible sites"] += 1


if __name__ == "__main__":
    figures()
    real_test()
    for data in product(range(1, 15), range(1, 15), range(1, 6), range(1, 6)):
        verify(*data)
    for k, v in sorted(stats.items()):
        print(k, v)
