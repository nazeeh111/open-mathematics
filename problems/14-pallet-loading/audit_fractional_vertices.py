"""Independent geometry, rank, denominator and indexing tests.

The exact elimination here operates on physical placement variables and
saturated unit cells. The companion reader instead eliminates in the
matrix coordinates. All printed finite tests require assertions enabled.
"""

from fractions import Fraction
from itertools import product

from fractional_vertices import (
    Family,
    Pair,
    accepts,
    chain,
    denominator,
    half,
    identity,
    read_word,
    vertex,
)

if not __debug__:
    raise RuntimeError("Run these checks with assertions enabled")


def direct_rank(incidences, support_size):
    """Gaussian elimination on active cell equations, over the rationals."""
    pivots = {}
    for support in sorted(incidences, key=len):
        row = {i: Fraction(1) for i in support}
        while row:
            first = max(row)
            factor = row[first]
            if first not in pivots:
                pivots[first] = {j: c / factor for j, c in row.items()}
                break
            for j, c in pivots[first].items():
                value = row.get(j, 0) - factor * c
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(pivots) == support_size


def replay(pair, model, check_rank=True):
    """Paint every real tile, checking its actual load at each cell."""
    W, H, a, b, total = model.instance
    d = pair.denominator
    assert pair.check(model)
    boxes = []
    for grid in pair.arrays(model):
        boxes.extend(grid.tile(t) for t in range(grid.count))
    assert len({box[:4] for box in boxes}) == len(boxes)
    occupied = [[] for _ in range(W * H)]
    assert sum(t[4] for t in boxes) == d * total
    for t, (x, y, w, h, value) in enumerate(boxes):
        assert (
            {w, h} == {a, b} and 0 <= x <= W - w and 0 <= y <= H - h and 0 < value <= d
        )
        for j in range(y, y + h):
            for i in range(x, x + w):
                occupied[j * W + i].append(t)
    gaps = [0] * (W * H)
    for j, row in enumerate(pair.V):
        for i, value in enumerate(row):
            for y in range((j + 1) * model.L - model.dy, (j + 1) * model.L):
                for x in range((i + 1) * model.D, (i + 1) * model.D + model.dx):
                    gaps[y * W + x] = value
    active = set()
    for cell, ids in enumerate(occupied):
        mass = sum(boxes[i][4] for i in ids)
        assert mass + gaps[cell] == d
        if mass == d:
            active.add(tuple(ids))
    if check_rank:
        assert direct_rank(active, len(boxes)) == vertex(pair)
    return boxes


def stochastic(n, d):
    """All nonnegative integer matrices of order n with line sums d."""
    rows = [row for row in product(range(d + 1), repeat=n) if sum(row) == d]

    def visit(left):
        if sum(left) == 0:
            yield ()
            return
        for row in rows:
            rem = tuple(x - y for x, y in zip(left, row))
            if min(rem) >= 0:
                for suffix in visit(rem):
                    yield (row,) + suffix

    return tuple(visit((d,) * n))


def compatible(Z, V, d):
    """Probe interlacing directly by summing the rectangles from scratch."""

    def cut(A, i, j):
        return sum(sum(row[:i]) for row in A[:j])

    for i, j in product(range(len(Z)), repeat=2):
        lo = max(cut(Z, i, j), cut(Z, i + 1, j + 1) - d)
        hi = min(cut(Z, i + 1, j), cut(Z, i, j + 1))
        if not lo <= cut(V, i, j) <= hi:
            return False
    return True


def exhaustive():
    for h in (2, 3, 4):
        model = Family(h, h + 1, h)
        trials = good = integral = extreme = 0
        for Z, V in product(stochastic(h, 2), stochastic(h - 1, 2)):
            trials += 1
            ok = compatible(Z, V, 2)
            try:
                pair = Pair(Z, V, 2)
            except ValueError:
                assert not ok
                continue
            assert ok
            good += 1
            is_integral = all(x % 2 == 0 for M in (Z, V) for row in M for x in row)
            integral += is_integral
            replay(pair, model)
            extreme += vertex(pair)
        assert integral == {2: 2, 3: 6, 4: 22}[h]
        print(
            "order",
            h,
            "pairs",
            trials,
            "compatible",
            good,
            "integral",
            integral,
            "vertices",
            extreme,
            flush=True,
        )


def figures():
    family = Family(4, 5, 4)
    trial = replay(half(), family)
    grids = replay(identity(4), family)
    assert len(grids) == 16 and all(v == 1 for *_, v in grids)
    groups = (
        {(0, 0), (4, 0), (4, 5), (12, 5), (0, 10), (8, 10), (8, 15), (12, 15)},
        {
            (0, 0),
            (0, 4),
            (0, 5),
            (0, 9),
            (5, 0),
            (4, 4),
            (5, 9),
            (4, 9),
            (9, 5),
            (8, 5),
            (9, 10),
            (8, 14),
            (13, 5),
            (13, 9),
            (13, 10),
            (13, 14),
        },
        {(0, 14), (4, 14), (9, 0), (13, 0)},
    )
    assert len(trial) == 28
    for positions, (w, num) in zip(groups, ((5, 1), (4, 1), (4, 2))):
        assert positions == {
            (x, y) for x, y, width, _, v in trial if (width, v) == (w, num)
        }
    print(
        "Opening figure",
        len(grids),
        "ordinary tiles and",
        len(trial),
        "weighted positions",
        flush=True,
    )
    assert vertex(half())
    for n in range(1, 6):
        f = chain(n)
        assert f.denominator == 1 << n and f.Z[-5][-3] == 1
        assert vertex(f)
        assert any(v == 1 for x, y, w, h, v in replay(f, Family(f.h, f.h + 1, f.h)))
    for d in range(2, 17):
        f = denominator(d)
        assert f.denominator == d and f.Z[0][2] == 1 and vertex(f)
        replay(f, Family(f.h, f.h + 1, f.h))
    print(
        "Physical rank tests for chain lengths 1 to 5 and denominators 2 to 16 passed",
        flush=True,
    )


def prices():
    count = tiles = 0
    for case in (half(), denominator(3), chain(1), chain(2)):
        h = case.h
        for f in (
            Family(h, 4 * h + 1, 6 * h + 1, 1, 2, 3, 2),
            Family(h, 2 * h + 1, 3 * h + 1, 2, 3, 3, 2),
        ):
            boxes = replay(case, f)
            tiles += len(boxes)
            count += 1
    print(
        "Nonunit prices",
        count,
        "cases with",
        tiles,
        "positive tile positions",
        flush=True,
    )


def compressed():
    # The maximum prices are witnessed by pure lists. The strict width
    # gaps follow from price per unit length as p*h < b.
    f = chain(2)
    h = f.h
    q = 2**4096 + 1
    p = q + 1
    b = h * p + 1
    a = h * q + 1
    board = Family(h, a, b, q, p, p, q)
    assert f.check(board)
    assert board.instance[-1] == h * h * p * q
    tested = 0
    for g in f.arrays(board):
        for index in (0, g.count // 2, g.count - 1):
            x, y, w, t, v = g.tile(index)
            assert 0 <= x <= board.W - w and 0 <= y <= board.H - t
            assert {w, t} == {a, b} and 0 < v <= f.denominator
            tested += 1
    print(
        "Count bits",
        board.instance[-1].bit_length(),
        "tile queries",
        tested,
        flush=True,
    )
    f = chain(32)
    assert f.denominator == 2**32 and f.Z[-5][-3] == 1
    assert f.check(Family(f.h, f.h + 1, f.h))
    print(
        "Compressed check of order", f.h, "with denominator", f.denominator, flush=True
    )


def reject():
    bad = (
        lambda: Family(1, 4, 3),
        lambda: Family(3, 3, 4),
        lambda: Family(3, 4, 3, 2, 2, 1, 1),
        lambda: Family(10, 4, 3),
        lambda: Pair(((1, 0), (0, 1)), ((2,),), 1),
        lambda: Pair(((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((0, 1), (1, 0)), 1),
        lambda: Pair(((True, 0), (0, 1)), ((1,),), 1),
        lambda: denominator(1),
        lambda: chain(0),
        lambda: half().check(Family(3, 4, 3)),
    )
    for test in bad:
        try:
            test()
        except ValueError:
            continue
        raise AssertionError("missed bad input")
    print("Rejected", len(bad), "invalid objects", flush=True)


def identity_access():
    trials = 0
    for h in range(2, 9):
        for model in (
            Family(h, h + 1, h),
            Family(h, 4 * h + 1, 6 * h + 1, 1, 2, 3, 2),
            Family(h, 2 * h + 1, 3 * h + 1, 2, 3, 3, 2),
        ):
            W, H, a, b, n = model.instance
            record = (h, model.q, model.p, model.r, model.s)
            word = model.word()
            assert read_word(W, H, a, b, n, word) == model
            assert read_word(W, H, b, a, n, model.word(True)) == model
            assert read_word(W, H, a, b, n + 1, word) is None
            for bad in (
                word[1:],
                word + "0",
                "x" + word[1:],
                "0" * len(word),
                word.encode(),
            ):
                assert read_word(W, H, a, b, n, bad) is None
            assert accepts(W, H, a, b, n, record)
            assert accepts(W, H, a, b, n - 1, record)
            assert not accepts(W, H, a, b, n + 1, record)
            assert not accepts(W - 1, H, a, b, n, record)
            assert not accepts(W, H - 1, a, b, n, record)
            assert not accepts(W, H, a, b, n, (True,) + record[1:])
            raw = [
                g.tile(i)[:4] for g in identity(h).arrays(model) for i in range(g.count)
            ]
            assert raw == [model.tile(i) for i in range(n)]
            trials += n
    h = 5 * (1 << 2048)
    f = Family(h, h + 1, h)
    W, H, a, b, n = f.instance
    record = h, 1, 1, 1, 1
    assert accepts(W, H, a, b, n, record) and not accepts(W, H, a, b, n + 1, record)
    assert read_word(W, H, a, b, n, f.word()) == f
    assert read_word(W, H, b, a, n, f.word(True)) == f
    assert f.tile(0) == (0, 0, a, b)
    assert f.tile(n - 1) == (W - a, H - b, a, b)
    assert f.tile(h * (h // 2)) == (0, (h // 2) * a - 1, b, a)
    print(
        "Identity comparisons",
        trials,
        "large order bits",
        h.bit_length(),
        "request bits",
        n.bit_length(),
        flush=True,
    )


if __name__ == "__main__":
    reject()
    identity_access()
    exhaustive()
    figures()
    prices()
    compressed()
