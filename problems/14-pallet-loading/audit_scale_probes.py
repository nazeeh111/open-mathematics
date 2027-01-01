"""Independent physical search for the probe submatrix claim."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable Python assertions for this audit")


def profile(D, a, b):
    return tuple((D - j * b) // a for j in range(D // b + 1))


def one(k, s, t, left, g, move, mirror, stats):
    a, b = 3 * k + 1, 4 * k + 1
    W, H = 3 * k * b + 1, 4 * k * a - 1
    c, d = 3 * k - 2, 4 * k - 3
    p, q = (3 * k - 5, 4 * k - 7) if left else (3, 4)
    u, v = g * (s * c + t * p), g * (s * d + t * q)
    e, h = 3 * v, 4 * u
    delta = h - e
    X0, Y0 = k * e + delta, k * h - delta
    X, Y = X0 + g - 1, Y0 + g - 1
    assert profile(W, a, b) == profile(X, u, v)
    assert profile(H, a, b) == profile(Y, u, v)
    assert delta > 0
    tiles = []
    for i, j in product(range(k), repeat=2):
        x0, y0 = j * e + delta * (j > i), i * h - delta * (i > j)
        r, z, rn, zn = (u, v, 4, 3) if i == j else (v, u, 3, 4)
        for m, l in product(range(rn), range(zn)):
            x, y = x0 + m * r, y0 + l * z
            if move:
                x += Q((2 * x + 1) * (g - 1), 2 * X0 + 1)
                y += Q((2 * y + 1) ** 2 * (g - 1), (2 * Y0 + 1) ** 2)
            if mirror & 1:
                x = X - x - r
            if mirror & 2:
                y = Y - y - z
            assert 0 <= x <= X - r and 0 <= y <= Y - z
            tiles.append((x, y, r, z))
    assert len(tiles) == 12 * k * k
    pairs = sorted(
        (i * u + j * v, i * a + j * b)
        for j in range(max(X, Y) // v + 1)
        for i in range((max(X, Y) - j * v) // u + 1)
    )

    def f(z):
        return max(B for A, B in pairs if A <= z)

    assert f(X) == W and f(Y) == H
    mapped = [
        (f(x), f(y), a if w == u else b, b if w == u else a) for x, y, w, hgt in tiles
    ]
    lines = [{} for _ in range(H)]
    for key, (x, y, w, hgt) in enumerate(mapped):
        assert 0 <= x <= W - w and 0 <= y <= H - hgt
        for r in range(y, y + hgt):
            assert not any(i in lines[r] for i in range(x, x + w))
            lines[r].update(dict.fromkeys(range(x, x + w), key))
    vac = [
        (x, r)
        for r, line in enumerate(lines)
        if len(line) < W
        for x in range(W)
        if x not in line
    ]
    assert len(vac) == k - 1
    assert sorted(y % b for x, y in vac) == list(range(k - 1))
    assert all(x % b == 0 and y % a == a - 1 for x, y in vac)
    assert sorted(x % a for x, y in vac) == list(range(a - k + 1, a))
    assert all(0 < y < H - 1 and 0 < x < W - 1 for x, y in vac)

    def probes(axis, src, dst):
        cuts = sorted(
            {0, src}
            | {w for tile in tiles for w in (tile[axis], tile[axis] + tile[axis + 2])}
        )

        def active(eta):
            vals = sorted(
                (tile[1 - axis], tile[1 - axis] + tile[3 - axis], m)
                for m, tile in enumerate(tiles)
                if tile[axis] < eta < tile[axis] + tile[axis + 2]
            )
            assert all(t[1] <= w[0] for t, w in zip(vals, vals[1:]))
            return {m for x, w, m in vals}

        # Verify every open strip of the source, then the generic cuts.
        for low, hi in zip(cuts, cuts[1:]):
            active(Q(low + hi, 2))
        blocks = defaultdict(list)
        for r in range(dst):
            upper = min(A for A, B in pairs if B > r)
            assert 0 < upper <= src
            blocks[upper].append(r)
        results = []
        last = 0
        for top, rows in sorted(blocks.items()):
            low = max(last, max(i for i in cuts if i < top))
            for count, r in enumerate(rows, 1):
                eta = low + (top - low) * Q(count, len(rows) + 1)
                assert eta not in cuts
                assert not results or results[-1][0] < eta
                assert r == len(results)
                sel = active(eta)
                expected = {
                    m
                    for m, tile in enumerate(mapped)
                    if tile[axis] <= r < tile[axis] + tile[axis + 2]
                }
                assert sel == expected
                results.append((eta, sel))
            last = top
            stats["largest equal threshold block"] = max(
                stats["largest equal threshold block"], len(rows)
            )
        return results

    xp, yp = probes(0, X, W), probes(1, Y, H)
    # Every probe pair contains exactly the mapped original label or no tile.
    for r, (_, row) in enumerate(yp):
        for j, (_, col) in enumerate(xp):
            target = lines[r].get(j)
            assert (row & col) == (set() if target is None else {target})
    # Recheck the entire permutation minor directly from source coordinates.
    for i, (x, _) in enumerate(vac):
        for j, (_, y) in enumerate(vac):
            xi, eta = xp[x][0], yp[y][0]
            assert (i == j) == (
                not any(
                    X1 < xi < X1 + w and Y1 < eta < Y1 + h for X1, Y1, w, h in tiles
                )
            )
    stats["boards"] += 1
    stats["tiles"] += len(tiles)
    stats["target lines"] += H + W
    stats["all mapped intersections"] += H * W
    stats["permutation entries"] += (k - 1) ** 2
    stats["moved rational layouts"] += int(move)


if __name__ == "__main__":
    stats = Counter()
    for k in range(2, 6):
        for s, t, left in (
            (1, 0, False),
            (1, 1, False),
            (1, 8, False),
            (1, 11, True),
            (4, 7, True),
        ):
            for g, move, mirror in (
                (1, False, 0),
                (1, False, 3),
                (5, True, 1),
                (3, True, 2),
            ):
                one(k, s, t, left, g, move, mirror, stats)
    print("PASS", dict(stats))
