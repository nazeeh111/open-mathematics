"""Independent geometric comparison for four-collar tiling compatibility.

All coordinates are integers. A and B are types 0 and 1 respectively.
The four sides are ordered west,east,south,north. Corners are ordered
southwest,southeast,northwest,northeast. Each corner is represented by
its width and height within the cell. Each ordinary side token stores
its type and penetration. The side order is bottom-to-top or left-to-right.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from random import Random

from cell_solver import Cell, Impossible

if not __debug__:
    raise RuntimeError("Run this audit with assertions enabled")


class BadCrop(Exception):
    """A tile across both exterior lines would be entered twice."""


def masks(n):
    return tuple((1 << i) | (1 << j) for i in range(n) for j in range(i + 1, n))


def hull_check(n, tuples, universe):
    """Each rejected four-bit tuple must miss a pairwise projection.
    The empty relation can be encoded by an empty clause."""
    if not tuples:
        return
    projections = {mask: {u & mask for u in tuples} for mask in masks(n)}
    for u in universe:
        if u not in tuples:
            assert any((u & mask) not in p for mask, p in projections.items()), (
                n,
                tuples,
                u,
            )


def finite():
    out = []
    for u, v, c in product(range(2), range(2), range(3)):
        good = set()
        for s in range(16):
            d, t, l, r = ((s >> i) & 1 for i in range(4))
            X = d + t - u
            Y = l + r - v
            if X in (0, 1) and Y in (0, 1) and X * Y == l + d - c:
                good.add(s)
        hull_check(4, good, range(16))
        out.append((u, v, c, len(good)))
    return out


def shape(a, b, k):
    return (b, a) if k == 0 else (a, b)


def make_crop(a, b, W, H, rng, mode):
    """Crop a cell out of an independently tiled plane. Four quadrants are
    tiled by horizontal or vertical layers, with randomly chosen types.
    Preserve all four outside neighboring lines and their corners.
    """
    if mode == 0:
        cx, cy = 0, 0
    elif mode == 1:
        cx, cy = rng.choice([0, W]), rng.randrange(H + 1)
    elif mode == 2:
        cx, cy = rng.randrange(W + 1), rng.choice([0, H])
    elif mode == 3:
        cx, cy = -rng.randrange(1, b + 1), -rng.randrange(1, b + 1)
    else:
        cx, cy = rng.randrange(W + 1), rng.randrange(H + 1)
    cell = {}
    for sx, sy in product((-1, 1), repeat=2):
        swap = rng.randrange(2)
        x0, y0 = (cy, cx) if swap else (cx, cy)
        X, Y = (H, W) if swap else (W, H)
        stepx, stepy = (sy, sx) if swap else (sx, sy)
        v = y0
        while v <= Y if stepy == 1 else v >= 0:
            k = rng.randrange(2)
            w, h = shape(a, b, k)
            u = x0
            while u <= X if stepx == 1 else u >= 0:
                p = min(u, u + stepx * w)
                q = min(v, v + stepy * h)
                x, y, ww, hh = (q, p, h, w) if swap else (p, q, w, h)
                for xx in range(max(-1, x), min(W + 1, x + ww)):
                    for yy in range(max(-1, y), min(H + 1, y + hh)):
                        assert (xx, yy) not in cell
                        cell[xx, yy] = (x, y, ww, hh)
                u += stepx * w
            v += stepy * h
    assert len(cell) == (W + 2) * (H + 2)
    if any(
        (x < 0 and x + w > W) or (y < 0 and y + h > H) for x, y, w, h in cell.values()
    ):
        raise BadCrop
    corners = []
    for q in range(4):
        i, j = q % 2, q // 2
        x, y, w, h = cell[(W if i else -1), (H if j else -1)]
        corners.append((W - x if i else x + w, H - y if j else y + h))
    sides = []
    for z in range(4):
        axis = z // 2
        N = (W, H)[axis]
        T = (H, W)[axis]
        i, j = ((0, 2), (1, 3), (0, 1), (2, 3))[z]
        start = corners[i][1 - axis]
        end = T - corners[j][1 - axis]
        data = []
        while start < end:
            perp = N if (z % 2) else -1
            token = cell[(start, perp) if axis else (perp, start)]
            assert token[1 - axis] == start
            typ = int(token[2] == a)
            pen = N - token[axis] if z % 2 else token[axis] + token[2 + axis]
            assert 0 <= pen < token[2 + axis]
            data.append((typ, pen))
            start += token[3 - axis]
        assert start == end
        sides.append(tuple(data))
    for z in range(4):
        i, j = ((0, 2), (1, 3), (0, 1), (2, 3))[z]
        if (
            rng.randrange(2)
            and not any(p for k, p in sides[z])
            and all(corners[v][z // 2] == 0 for v in (i, j))
        ):
            sides[z] = ()
            corners[i] = corners[j] = (0, 0)
    interior = tuple(
        sorted(
            (x, y, w, h)
            for x, y, w, h in set(cell.values())
            if x >= 0 and y >= 0 and x + w <= W and y + h <= H
        )
    )
    return tuple(corners), tuple(sides), interior


def render(a, b, W, H, corners, sides):
    """Build a union bit mask or signal overlapping intrusions."""
    bits = 0
    for x, y, w, h in pieces(a, b, W, H, corners, sides):
        assert x >= 0 and y >= 0 and x + w <= W and y + h <= H
        row = ((1 << w) - 1) << x
        mask = sum(row << (j * W) for j in range(y, y + h))
        if bits & mask:
            return None
        bits |= mask
    return bits


def pieces(a, b, W, H, corners, sides):
    for i, (w, h) in enumerate(corners):
        yield (W - w if i % 2 else 0, H - h if i >= 2 else 0, w, h)
    for z, seq in enumerate(sides):
        axis = z // 2
        i, j = ((0, 2), (1, 3), (0, 1), (2, 3))[z]
        start = corners[i][1 - axis]
        for k, depth in seq:
            w, h = shape(a, b, k)
            if axis:
                yield (start, H - depth if z % 2 else 0, w, depth)
            else:
                yield (W - depth if z % 2 else 0, start, depth, h)
            start += w if axis else h
        if seq:
            assert start + corners[j][1 - axis] == (W if axis else H)
        else:
            assert corners[i] == (0, 0) == corners[j] or start + corners[j][
                1 - axis
            ] == (W if axis else H)


def tile(a, b, W, H, occ):
    """Direct exact cover by anchoring the first uncovered unit square."""
    if occ is None:
        return None
    full = (1 << (W * H)) - 1
    if (W * H - occ.bit_count()) % (a * b):
        return None
    cand = []
    for w, h in ((a, b), (b, a)):
        if w > W or h > H:
            continue
        bits = sum(((1 << w) - 1) << (y * W) for y in range(h))
        cand.append((w, h, bits))

    @lru_cache(None)
    def rec(bits):
        if bits == full:
            return ()
        todo = full ^ bits
        idx = (todo & -todo).bit_length() - 1
        y, x = divmod(idx, W)
        ans = None
        for w, h, mask in cand:
            if x + w > W or y + h > H or (mask << idx) & bits:
                continue
            rest = rec(bits | (mask << idx))
            if rest is not None:
                assert ans is None, ("two interiors", a, b, W, H, occ, ans, rest)
                ans = ((x, y, w, h),) + rest
        return ans

    out = rec(occ)
    rec.cache_clear()
    return tuple(sorted(out)) if out is not None else None


def shuffles(data):
    seq = [[p for k, p in data if k == i] for i in (0, 1)]
    for where in combinations(range(len(data)), len(seq[0])):
        rank = [0, 0]
        order = []
        for j in range(len(data)):
            k = int(j not in where)
            order.append((k, seq[k][rank[k]]))
            rank[k] += 1
        yield tuple(order)


def sample(a, b, W, H, rng, trial):
    corners, sides, expected = make_crop(a, b, W, H, rng, trial % 7)
    defective = False
    if trial % 4 == 0:
        # Perturb an arbitrary contact, keeping tangent lengths.
        choices = [(i, j) for i, s in enumerate(sides) for j in range(len(s))]
        if choices:
            i, j = rng.choice(choices)
            k, u = sides[i][j]
            nx = (u + 1) % min(shape(a, b, k)[i // 2], (W, H)[i // 2] + 1)
            data = list(sides)
            item = list(data[i])
            item[j] = (k, nx)
            data[i] = tuple(item)
            sides = tuple(data)
            defective = True
    if not defective:
        assert tile(a, b, W, H, render(a, b, W, H, corners, sides)) == expected
    return corners, sides, defective


def compare(a, b, W, H, corners, sides):
    """Translate geometric orders to the solver's short-before-long convention.
    For each assignment, compare its clauses and its unique interior to the
    direct oracle. Also check the solver output with no explicit pins.
    """
    V = []
    converted = []
    for z, seq in enumerate(sides):
        l = [tuple(u for k, u in seq if k == (t ^ (z // 2))) for t in range(2)]
        i, j = ((0, 2), (1, 3), (0, 1), (2, 3))[z]
        present = seq or corners[i] != (0, 0) or corners[j] != (0, 0)
        V.append(tuple(l) if present else None)
        opts = []
        for S in shuffles(seq):
            decisions = {}
            i = j = 0
            for k, u in S:
                if k ^ (z // 2):
                    decisions.update({(z, m, j): int(m < i) for m in range(len(l[0]))})
                    j += 1
                else:
                    i += 1
            opts.append((S, decisions))
        converted.append(opts)
    try:
        model = Cell(a, b, W, H, V, corners)
        z = model.F.solve()
        decoded = tuple(sorted(model.placement(z)))
        viable = True
    except Impossible:
        model = None
        viable = False
    n = pos = overlap = 0
    for instance in product(*converted):
        decisions = {k: v for seq, d in instance for k, v in d.items()}
        s = tuple(seq for seq, d in instance)
        occ = render(a, b, W, H, corners, s)
        overlap += int(occ is None)
        actual = tile(a, b, W, H, occ)
        pred = None
        if model is not None:
            assert model.F.keys == decisions.keys()
            if not any(
                all(decisions[k] == v for k, v in term) for term in model.F.bans
            ):
                pred = tuple(sorted(model.placement(decisions)))
        if model is not None and decisions == z:
            assert decoded == actual
        assert pred == actual, (a, b, W, H, corners, sides, s, pred, actual)
        n += 1
        pos += int(actual is not None)
    assert bool(pos) == viable
    return n, pos, overlap


def run(boards=540, seed=10231, narrow=False):
    rng = Random(seed)
    count = Counter()
    for trial in range(boards):
        a, b = rng.choice(
            (
                (3, 4),
                (3, 5),
                (3, 7),
                (4, 5),
                (4, 7),
                (5, 6),
                (5, 7),
                (6, 7),
                (7, 8),
                (5, 9),
                (6, 11),
                (7, 9),
            )
        )
        W, H = [rng.randrange(max(2 * b, (a * b + 1) // 2), a * b) for _ in range(2)]
        if narrow:
            W = rng.randrange(1, 2 * b)
            if trial % 2:
                H = rng.randrange(1, 2 * b)
            if trial % 3 == 0:
                W, H = H, W
        if narrow:
            try:
                corners, sides, mut = sample(a, b, W, H, rng, trial)
            except BadCrop:
                count["through tile"] += 1
                continue
        else:
            corners, sides, mut = sample(a, b, W, H, rng, trial)
        if prod(comb(len(side), sum(k == 0 for k, _ in side)) for side in sides) > 1600:
            count["large order set"] += 1
            continue
        n, pos, overlap = compare(a, b, W, H, corners, sides)
        count.update(
            boards=1,
            orders=n,
            successful=pos,
            overlap=overlap,
            mutations=int(mut),
            empty=int(not pos),
            varying=int(pos > 1),
            blank_side=int(any(not s for s in sides)),
            partial_corner=int(any(bool(w) != bool(h) for w, h in corners)),
        )
        if (trial + 1) % 100 == 0:
            print(
                "narrow" if narrow else "wide",
                trial + 1,
                "trials",
                count["orders"],
                "orders",
                flush=True,
            )
    return count


def fixed_examples():
    corners = ((1, 1), (8, 1), (1, 7), (8, 7))
    sides = (((0, 1), (1, 1)), ((0, 8), (1, 0)), ((0, 1), (1, 1)), ((1, 6), (0, 7)))
    assert compare(9, 10, 28, 27, corners, sides) == (16, 12, 0)
    locations = {(0, 1): (1, 11), (0, 0): (10, 11), (1, 0): (10, 1)}
    for instance in product(*(tuple(shuffles(s)) for s in sides)):
        right = int(instance[1][0][0] == 0)
        top = int(instance[3][0][0] == 0)
        occ = render(9, 10, 28, 27, corners, instance)
        actual = tile(9, 10, 28, 27, occ)
        if right and top:
            assert actual is None
        else:
            assert [r[:2] for r in actual if r[2] == 10] == [locations[right, top]]
    huge = 2**16384 + 1
    for d1, d2 in product(range(3), repeat=2):
        data = (((0, d1),), ((0, d2),), (), ())
        assert compare(2, huge, 2, 2, ((0, 0),) * 4, data) == (
            1,
            int(d1 + d2 == 2),
            int(d1 + d2 > 2),
        )
    print(
        "The 28 by 27 example and nine 16,385-bit tile-side tests passed.", flush=True
    )


def main():
    counts = [v for u, w, c, v in finite()]
    assert counts == [5, 3, 0, 3, 5, 1, 3, 5, 1, 1, 5, 3]
    print("Four-bit truth table sizes", counts, flush=True)
    fixed_examples()
    narrow = run(1100, 36591, True)
    print("Narrow cases", dict(narrow), flush=True)
    wide = run()
    print("Wide cases", dict(wide), flush=True)
    total = narrow + wide
    print("All generated cases", dict(total), flush=True)


if __name__ == "__main__":
    main()
