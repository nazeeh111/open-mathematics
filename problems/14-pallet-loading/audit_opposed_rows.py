"""Check opposed openings using literal future reservations and a cell replay.

The profile oracle does not know the renewal clocks or the one-period lemma.
It tries both orientations whenever the next unreserved cell starts a tile.
The exterior words are bottom-up. A codes are horizontal residues modulo b.
B codes are minus one minus horizontal residues modulo a.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, pairwise, product
from random import Random

from opposed_rows import opposed_rows


def need(test, *context):
    if not test:
        raise AssertionError(context)


def contacts(a, b, x, row, slot):
    """All complete incident rectangles, including parts outside the strip."""
    y = 0
    for k, p in enumerate(row):
        if k == sum(slot):
            y += a * b
        w, h, t = (a, b, ~p) if p < 0 else (b, a, p)
        yield (x - ((x - t) % w), y, w, h)
        y += h


def reserved(a, b, x, row, slot, left):
    # Return (bottom, remaining width, height) in increasing height order.
    cut = x + 1 if left else x
    return tuple(
        (y, origin + w - cut, h)
        for origin, y, w, h in contacts(a, b, x, row, slot)
        if origin < cut < origin + w
    )


@lru_cache(100000)
def choices(a, b, H, state):
    advances = set()

    def visit(y, i, profile):
        if y == H:
            need(i == len(state))
            advances.add(tuple(profile))
            return
        stop, w, h = state[i] if i < len(state) else (H, 0, 0)
        if stop == y:
            visit(y + h, i + 1, profile + ([(y, w - 1, h)] if w > 1 else []))
            return
        for w, h in ((a, b), (b, a)):
            if y + h <= stop:
                visit(y + h, i, profile + [(y, w - 1, h)])

    visit(0, 0, [])
    return advances


def shuffles(U, V):
    for slots in combinations(range(len(U) + len(V)), len(U)):
        A, B = iter(U), iter(V)
        yield tuple(next(A) if i in slots else next(B) for i in range(len(U) + len(V)))


def ports(U, V):
    for i in range(len(U) + 1):
        for j in range(len(V) + 1):
            for lower in shuffles(U[:i], V[:j]):
                for upper in shuffles(U[i:], V[j:]):
                    yield (i, j), lower + upper


def paint(a, b, D, left, right, X, Y, answer, stats):
    def column(x, row, slot=(0, 0)):
        return set(contacts(a, b, x, row, slot))

    L, R = column(-1, left, X), column(D, right, Y)
    H = sum(t[3] for t in L) + a * b
    tiles = L | R
    rows = []
    for x, w in enumerate(answer):
        seq = list(contacts(a, b, x, w, (len(w), 0)))
        tiles.update(seq)
        rows.append(set(seq))
    # Every cell is assigned once, including strips at the two external faces.
    painted = {}
    for tile in tiles:
        X0, Y0, W, H0 = tile
        need((W, H0) in ((a, b), (b, a)) and 0 <= Y0 <= H - H0)
        for i in range(max(-1, X0), min(D + 1, X0 + W)):
            for j in range(Y0, Y0 + H0):
                need((i, j) not in painted, tile, painted.get((i, j)))
                painted[i, j] = tile
    for x, Q in enumerate([L, *rows, R], start=-1):
        need({painted[x, y] for y in range(H) if (x, y) in painted} == Q)
    need(len(painted) == D * H + 2 * (H - a * b))
    stats["painted tiles"] += len(tiles)
    stats["changes"] += sum(len(p) != len(q) for p, q in pairwise(answer))


def sweep(a, b, U, V, max_D, stats, rng, starts=None):
    H = a * b + a * len(U) + b * len(V)
    gates = tuple(ports(U, V))
    if starts is None:
        starts = gates
    for X, w in starts:
        candidates = [(Y, f) for Y, f in gates if (X[0] - Y[0]) * (X[1] - Y[1]) < 0]
        if not candidates:
            continue
        future = {reserved(a, b, -1, w, X, True)}
        for Y, f in candidates:
            direct = reserved(a, b, 0, f, Y, False) in future
            need((opposed_rows(a, b, 0, w, f, X, Y) == []) == direct)
            stats["direct joins"] += 1
        for d in range(1, max_D + 1):
            future = {q for s in future for q in choices(a, b, H, s)}
            stats["profiles"] += len(future)
            tests = candidates if len(candidates) <= 6 else rng.sample(candidates, 6)
            for Y, f in tests:
                ok = reserved(a, b, d, f, Y, False) in future
                cols = opposed_rows(a, b, d, w, f, X, Y)
                need((cols is not None) == ok, a, b, d, w, f, X, Y, ok)
                stats["positive" if ok else "negative"] += 1
                if ok:
                    need(len(cols) == d)
                    paint(a, b, d, w, f, X, Y, cols, stats)
    choices.cache_clear()


def examples():
    a, b = 4, 5
    L = (-4, -2, -4, 0)
    R = (0, -4, -2, -4)
    X = (0, 2)
    Y = (1, 1)
    cols = opposed_rows(a, b, 30, L, R, X, Y)
    need(cols is not None)
    # A single run of the A phase makes 30 possible even though the ordinary
    # no-transfer order has to wait for eligible cuts at 15, 25, and 35.
    stats = Counter()
    paint(a, b, 30, L, R, X, Y, cols, stats)
    need(opposed_rows(2, 3, 10, (-2, 2, 0), (2, 0, -2), (1, 1), (2, 0)) is None)
    print(
        "Single-phase exception",
        len(cols),
        "columns and",
        stats["painted tiles"],
        "tiles including the collars",
    )
    for arg in (
        (a, b, -1, L, R, X, Y),
        (a, b, 30, L, R, X, X),
        (a, b, 30, L, R, (1, 0), Y),
        (a, b, 30, L + (5,), R, X, Y),
        (a, b, 30, L, R + (0,), X, Y),
    ):
        try:
            opposed_rows(*arg)
        except ValueError:
            continue
        raise AssertionError(arg)


def main():
    examples()
    stats = Counter()
    rng = Random(392)
    for n in (1, 2):
        for U in product(range(3), repeat=n):
            for V in ((-1,), (-2,)):
                sweep(2, 3, U, V, 12, stats, rng)
    print("All 2 by 3 orders through width 12", dict(stats), flush=True)
    for a, b, trials in ((2, 5, 8), (3, 4, 12), (3, 5, 10), (4, 5, 6)):
        for k in range(trials):
            U = tuple(rng.randrange(b) for i in range(b - 1))
            V = tuple(~rng.randrange(a) for j in range(a - 1))
            gates = [
                (X, w) for X, w in ports(U, V) if X not in ((0, 0), (len(U), len(V)))
            ]
            sweep(a, b, U, V, 2 * a * b, stats, rng, rng.sample(gates, 2))
        print("Cumulative through", a, b, dict(stats), flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
