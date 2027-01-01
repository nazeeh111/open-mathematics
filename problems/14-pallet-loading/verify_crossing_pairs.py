"""Check the figures and decision scope on the original five integers.

Run without arguments for a short replay. Add --large-remainders for the
positive-side extension, including arithmetic lifts on rescaled boards.
"""

from collections import Counter
from math import gcd
from sys import argv

from waste_kernel import Grid, Instance, check_grids

from crossing_ranks import analyze, decide, lower_plan, optimum, parameters, solve


def need(check, *info):
    if not check:
        raise ArithmeticError(*info)


def validate(X, plan, inspect_all=True):
    W, H, a, b, n = X
    need(plan and plan.count >= n, X, plan)
    grids = [plan.grid_at(i) for i in range(plan.slots)]
    grids = tuple(g for g in grids if g is not None)
    need(check_grids(Instance(W, H, a, b, plan.count), grids), X, plan)
    if inspect_all:
        cells = {
            Grid(x + i * w, y + j * h, w, h, 1, 1)
            for x, y, w, h, c, r in grids
            for i in range(c)
            for j in range(r)
        }
        need(len(cells) == plan.count, X, plan)
        for i in range(plan.count):
            cells.remove(plan.tile_at(i))
        need(not cells)
    return grids


def demo():
    for W, H, a, b, n in [
        (448, 160, 17, 29, 145),
        (457, 162, 17, 30, 144),
        (1178, 310, 23, 42, 377),
        (1568, 538, 31, 57, 477),
        (1833, 628, 36, 67, 476),
    ]:
        X = Instance(W, H, a, b, n)
        p = optimum(*X[:4])
        need(p and p.count == n)
        need(decide(*X) and decide(*X[:4], n + 1) is False)
        cells = validate(X, solve(*X))
        stats = p.board
        d = stats.m * stats.g - stats.beta * (stats.q // stats.unit)
        print(f"{W} by {H}, {a} by {b} | optimum {n} | {len(cells)} grids | Delta {d}")
        if W < 500:
            ranks = [
                [p._row(i, j)[0] - p._row(i, j - 1)[0] for j in (1, 2, 3)]
                for i in (1, 2)
            ]
            need(ranks == [[4, 0, 5], [2, 6, 1]])
            need(p.crossing(1, 1) == ((4, 116, 119) if b == 29 else (4, 120, 119)))
        if W == 448:
            tiles = [p.tile_at(i) for i in range(n)]
            words = Counter()
            for x in range(13, W, 29):
                col = sorted(
                    (tile.y, "H" if tile.w == b else "V")
                    for tile in tiles
                    if tile.x <= x < tile.x + tile.w
                )
                word = "".join(v for _, v in col).replace("HH", "H")
                words[word] += 1
            need(
                words
                == {
                    "HHHVV": 4,
                    "HVHHV": 2,
                    "HVHVH": 2,
                    "HVVHH": 1,
                    "VHVHH": 5,
                    "VVHHH": 1,
                }
            )
            rows = []
            for y in range(10, H, b):
                row = [t for t in tiles if t.y <= y < t.y + t.h]
                rows.append((sum(t.w == b for t in row), W - sum(t.w for t in row)))
            need(rows == [(9, 0), (9, 0), (9, 0), (13, 3), (11, 10), (9, 0)])
        if W == 1178:
            need(p.crossing(1, 1) == p.crossing(2, 2) == (10, 420, 414))
            need(p.removed == 1 and p.shortened == 2)
        multiple = 2**1300 + 3
        scale = Instance(
            H * multiple + multiple - 1, W * multiple + 1, b * multiple, a * multiple, n
        )
        validate(scale, solve(*scale))
        need(decide(*scale[:4], n + 1) is False)
    for X, expect in [
        (Instance(1605, 292, 31, 53, 285), True),
        (Instance(1662, 302, 32, 55, 285), False),
        (Instance(1662, 302, 32, 55, 284), True),
        (Instance(457, 162, 17, 30, 145), False),
        (Instance(33, 18, 4, 7, 21), False),
        (Instance(111, 25, 7, 11, 36), None),
    ]:
        actual = decide(*X)
        if X.W == 111:
            need(actual is not False)
        else:
            need(actual == expect, X, actual)
        if actual:
            validate(X, solve(*X))
    need(decide(5, 5, 2, 3, 4) is True)
    need(decide(6, 6, 2, 3, 6) is None)
    for invalid in ((0, 5, 2, 3, 4), (5, 5, -1, 3, 4), (5, 5, 2, 3, True)):
        try:
            solve(*invalid)
        except ValueError:
            pass
        else:
            raise ArithmeticError("invalid original input accepted")
    print(
        "Opening drawings, sample words, stacked deletions and 1,301-bit scales passed."
    )


def extension():
    stats = Counter()
    for a in range(4, 30):
        for ell in range(1, a):
            if gcd(a, ell) > 1:
                continue
            b = 5 * a - ell
            for m in range(1, (a - 1) // ell + 1):
                for beta in range(1, min(a - m, 9)):
                    e = gcd(m, beta)
                    for d in range(1, a * e // (m + beta) + 1):
                        c, q = beta * d // e, m * d // e
                        for add in (1, 2):
                            D, F = c * ell % a + add * a, m * ell
                            W, H = (c + q) * b + D, (m + beta) * b + F
                            n, rem = divmod(W * H - D * F, a * b)
                            if rem:
                                continue
                            z = parameters(W, H, a, b, n)
                            if not z:
                                continue
                            answer = analyze(z)
                            if answer is None:
                                continue
                            stats["positive" if answer else "negative"] += 1
                            stats["negative g"] += z.g < 0
                            plan = answer or lower_plan(z)
                            if not plan:
                                continue
                            if stats["physical"] < 360 or (
                                z.g >= 0 and stats["physical"] < 800
                            ):
                                X = Instance(W, H, a, b, plan.count)
                                validate(X, plan, stats["physical"] % 60 == 0)
                                need(decide(*X) is True)
                                if plan.count < n and answer is False:
                                    need(decide(W, H, a, b, n) is False)
                                stats["physical"] += 1
    print("Larger remainders", dict(stats))


if __name__ == "__main__":
    demo()
    if argv[1:] == ["--large-remainders"]:
        extension()
    elif argv[1:]:
        raise SystemExit("only --large-remainders is supported")
