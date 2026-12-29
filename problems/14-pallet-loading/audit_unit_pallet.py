"""Rebuild the odd-parameter two-orientation family, checking all contacts."""

import re
from collections import Counter
from itertools import pairwise, product
from pathlib import Path

from unit_obstacles import Grid, as_unit_grids, estimate, frozen_region, verify


def make(h):
    if h < 3 or not h % 2:
        raise ValueError("Need odd h>=3")
    r = (h - 1) // 2
    a = h + 1
    b = h * a + 1
    W = h * a * b + 1
    H = h * b + 2 * h * a
    # Active runs are (lower, upper, abscissa, tile width, tile height).
    live = []
    grids = []
    zero_width = []

    def start(x, y, n, hor, reverse):
        if not n:
            return
        tw, th = (b, a) if hor else (a, b)
        if reverse:
            y = H - y - n * th
        z = y + n * th
        assert 0 <= y < z <= H and 0 <= x <= W
        assert all(z <= t or y >= u for t, u, _, _, _ in live)
        live.append((y, z, x, tw, th))

    def end(x, y, z, reverse, allowed_gap=0):
        nonlocal live
        if reverse:
            y, z = H - z, H - y
        keep = []
        length = z - y
        for t, u, old, tw, th in live:
            if t >= z or u <= y:
                keep.append((t, u, old, tw, th))
                continue
            l, v = max(t, y), min(u, z)
            assert (l - t) % th == (v - t) % th == (x - old) % tw == 0 and x >= old
            length -= v - l
            if x > old:
                grids.append((old, l, x, v, tw, th))
            else:
                zero_width.append((x, v - l, tw, th))
            if t < l:
                keep.append((t, l, old, tw, th))
            if v < u:
                keep.append((v, u, old, tw, th))
        assert length == allowed_gap
        live = keep

    gaps = []
    start(0, 0, r, True, False)
    start(0, r * a, r + 1, False, False)
    start(0, r * a + (r + 1) * b, h + 1, True, False)
    start(0, r * a, r, False, True)
    start(0, 0, r, True, True)
    for i in range(1, h + 1):
        flip = not i % 2
        X = i * h * b
        Y = X + i * b
        Z = Y + b
        u = r - (i - 1) // 2
        U = u * a + r * b
        first = U + b + (i - 1) * a
        last = U + (h + i) * a
        end(X, first, first + (h + 1) * a, flip)
        start(X, last, 1, False, flip)
        gaps.append((X, H - last if flip else first, a - 1))
        end(X + 1, U, first, flip)
        start(X + 1, U, h + i, True, flip)
        if i == h:
            break
        A = (u - 1) * a
        B = A + (u - 1) * b
        C = B + (h + 1) * a
        T = C + (r - u + 1) * b
        end(Y, A, C + 1, flip)
        start(Y, A, u - 1, False, flip)
        start(Y, B, h + 1, True, flip)
        gaps.append((Y, H - C - 1 if flip else C, 1))
        end(Y + 1, C, T, flip, 1)
        start(Y + 1, C, r - u + 1, False, flip)
        end(Z, B, T, flip)
        start(Z, B, r - u + 1, False, flip)
        # At the last exchange these rows end at the same cut, after reversal.
        assert (Z == (i + 1) * h * b) == (i == h - 1)
        start(Z, B + (r - u + 1) * b, h + 1, True, flip)
    end(W, 0, H, False)
    assert not live
    assert zero_width == [(h * h * b, (h + 1) * a, b, a)]
    return W, H, a, b, grids, gaps


def swept(h, grids, gaps):
    a = h + 1
    b = h * a + 1
    W = h * a * b + 1
    H = h * b + 2 * h * a
    events = {}
    for x, y, z, t, w, d in grids:
        assert (w, d) in {(a, b), (b, a)}
        assert 0 <= x < z <= W and 0 <= y < t <= H and (z - x) % w == (t - y) % d == 0
        events.setdefault(x, []).append((1, y, t, d))
        events.setdefault(z, []).append((-1, y, t, d))
    for x, y, d in gaps:
        events.setdefault(x, []).append((1, y, y + d, 0))
        events.setdefault(x + 1, []).append((-1, y, y + d, 0))
    active = set()
    prev = (0, 0)
    rises = [0, 0]
    assert min(events) == 0 and max(events) == W
    for x in sorted(events):
        for sign, y, z, d in sorted(events[x]):
            if sign < 0:
                active.remove((y, z, d))
            else:
                assert (y, z, d) not in active
                active.add((y, z, d))
        if x == W:
            assert not active
            break
        col = sorted(active)
        assert col[0][0] == 0 and col[-1][1] == H
        assert all(t[1] == u[0] for t, u in pairwise(col))
        now = tuple(sum((z - y) // d for y, z, d in col if d == s) for s in (a, b))
        for j in range(2):
            rises[j] += int(now[j] > prev[j])
        prev = now
    count = sum((z - x) // w * ((t - y) // d) for x, y, z, t, w, d in grids)
    assert rises == [2 * h, 2 * h] and count == 2 * h * h * a + h * h * b + 1
    assert sum(n for _, _, n in gaps) == b - 2 == W * H - a * b * count
    return count


def expanded(grids):
    return {
        (i, j, w, d)
        for x, y, z, t, w, d in grids
        for i, j in product(range(x, z, w), range(y, t, d))
    }


def run():
    text = Path(__file__).with_name("unit-obstacles.tex").read_text()
    a, b = 4, 13
    diagram = []
    for key, X, Y, Z, T in re.findall(
        r"\\(across|uprightgrid)\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}", text
    ):
        w, d = (b, a) if key == "across" else (a, b)
        diagram.append((int(X), int(Y), int(Z), int(T), w, d))
    gaps = [(39, 30, 3), (52, 16, 1), (78, 26, 3), (104, 46, 1), (117, 34, 3)]
    assert ",".join("/".join(map(str, t)) for t in gaps) in text
    assert len(diagram) == 21
    assert swept(3, diagram, gaps) == 190
    pack = make(3)
    assert expanded(pack[-2]) == expanded(diagram) and gaps == pack[-1]
    print("Pallet figure, 21 grids, 190 individual anchors, 11 vacant cells")
    for turn in (False, True):
        W, H, a, b = 157, 63, 4, 13
        horizontal = []
        vertical = []
        if turn:
            W, H = H, W
        for x, y, z, t, w, d in diagram:
            if turn:
                x, y, z, t, w, d = y, x, t, z, d, w
            g = Grid(x, y, (z - x) // w, (t - y) // d)
            (horizontal if w == b else vertical).append(g)
        p = frozen_region(W, H, a, b, horizontal)
        target = sum(g.count for g in vertical)
        plan = as_unit_grids(vertical, a, b)
        assert verify(p, target, plan)
        assert not verify(p, target + 1, plan)
        e = estimate(p)
        assert e.lower <= target <= e.upper
        print(
            "Actual fixed grids, free grids, free tiles, upper",
            len(horizontal),
            len(plan),
            target,
            e.upper,
        )
    stats = Counter()
    for h in [*range(3, 82, 2), 127, 255, 511]:
        _, _, _, _, grids, gaps = make(h)
        n = swept(h, grids, gaps)
        stats["instances"] += 1
        stats["coincident_cuts"] += 1
        stats["grids"] += len(grids)
        stats["gaps"] += len(gaps)
        stats["counts"] += n
    print("Stack construction and independent column counts", dict(stats))


if __name__ == "__main__":
    run()
