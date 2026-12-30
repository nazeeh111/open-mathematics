"""Reproducible arithmetic, geometric and figure replays for tall-majority.tex."""

import re
from collections import Counter
from pathlib import Path
from random import Random

from track_stretch import coefficients

from audit_covers import example, inspect, nearby, raw
from cover_bounds import (
    Plan,
    decide,
    encode,
    exact,
    pieces,
    read,
    second,
    second_exact,
    second_ratio,
    thresholds,
    verify,
)
from cover_second import SecondReader

# f,s,t,q,a,b,H,n,lower width,upper width
CASES = [
    (4, 5, 53, 6, 205, 239, 2015, 3127, 76037, 76037),
    (11, 16, 29, 17, 307, 325, 8577, 13775, 160244, 160244),
    (13, 20, 62, 21, 820, 859, 27840, 44206, 1118458, 1118458),
    (8, 11, 21, 12, 145, 157, 2887, 5019, 39577, 39577),
    (7, 10, 30, 11, 199, 217, 3563, 5910, 71629, 71629),
    (5, 11, 23, 12, 193, 209, 3264, 4669, 57701, 57701),
    (5, 8, 17, 9, 62, 69, 862, 2125, 10547, 10547),
    (1, 5, 8, 6, 43, 50, 293, 328, 2408, 2408),
]


def figures(count):
    source = Path(__file__).with_name("tall-majority.tex").read_text()
    lanes = re.findall(r"\\clane\{(\d+)\}\{([\d/,]+)\}", source)
    assert len(lanes) == 14
    reader = SecondReader(3, 4, 5, 2, 1)
    cells = set()
    positions = []
    for i, (label, data) in enumerate(lanes):
        assert str(i) == label and len(data.split(",")) == 9
        bottom = 0
        for r, group in enumerate(data.split(",")):
            y, flag, offset = map(int, group.split("/"))
            assert reader.packet(i, r)[:2] == (flag, offset) and y == bottom
            x = 4 * i + offset
            pos = (x, y, 4 + flag, 6 + flag)
            for u in range(x, x + 4 + flag):
                for v in range(y, y + 6 + flag):
                    assert 0 <= u < 65 and 0 <= v < 59 and (u, v) not in cells
                    cells.add((u, v))
            positions.append(pos)
            bottom += 6 + flag
        assert bottom == 59
    assert len(cells) == 14 * (4 * 4 * 6 + 5 * 5 * 7)
    count["figure packets"] = len(positions)
    count["illustrative cells"] = len(cells)

    # Figure 2, all ranks of eleven short jobs on one cover.
    jobs = [(r, j) for r in range(4) for j in [0]]
    jobs += [(r, 3) for r in range(3, 7)]
    jobs += [(r, 5) for r in range(6, 9)]
    assert {y for r, j in jobs for y in range(6 * r + j, 6 * r + j + 6)} == set(
        range(59)
    )
    # Figures 3 and 4, label tables, the two exceptional tracks and color five.
    table = [
        [(0, 0, 0), (0, 1, 0), (1, 0, 2), (1, 1, 2), (2, 0, 4), (2, 1, 4), (3, 1, 5)],
        [(0, 0, 1), (0, 1, 1), (1, 0, 3), (1, 1, 3), (2, 0, 5), (3, 0, 6), (3, 1, 6)],
    ]
    colors = {}
    for E, rows in enumerate(table):
        cover = []
        for rank, (u, x, c) in enumerate(rows):
            assert colors.setdefault(c, [E + u, {}])[0] == E + u
            assert x not in colors[c][1]
            v = 0 if u <= 1 else 1
            j = 3 * v + x
            r = rank + int(u > 0) + int(u == 3)
            assert r - j == (
                0 if u == 0 else 4 if u == 3 else 3 - v - (u * 2 + x - rank)
            )
            cover.append((r, j))
            colors[c][1][x] = (v, j, r - j)
        assert len({y for r, j in cover for y in range(6 * r + j, 6 * r + j + 7)}) == 49
        if not E:
            assert cover == [(0, 0), (1, 1), (3, 0), (4, 1), (5, 3), (6, 4), (8, 4)]
    assert colors[5] == [3, {0: (1, 3, 2), 1: (1, 4, 4)}]
    assert all(len(p) == 2 for _, p in colors.values()) and len(colors) == 7
    for j in range(23):
        P = example(4, 5, 14 * j + 11, 1, 9 * j + 7, 6)
        assert P.minimum == P.upper == P.t * 6 * P.b + 9 * j + 8
        assert P.cycle_cost - P.lower_cost == j // 3
        assert P.lower_cost - (7 * P.t + 10) // 11 == 1 + j // 11
        count["gap pairs"] += 1


def template(count):
    # Work directly from the manuscript's bit rows, on a unit-height grid.
    from cover_bounds import _template

    source = Path(__file__).with_name("tall-majority.tex").read_text()
    table = source.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    masks = [int(token, 16) for token in table.split()]
    assert len(masks) == 23
    front = [0] * 203
    maxima = []
    for i, mask in enumerate(masks):
        assert mask.bit_count() == 5 and 0 < mask < 65536
        next_front = []
        y = 0
        for r in range(16):
            flag = 1 - ((mask >> r) & 1)
            end = y + 12 + flag
            left = max(front[y:end])
            next_front.extend([left + flag] * (end - y))
            assert (flag, left) == _template()[i][r]
            y = end
        assert y == len(next_front) == 203
        front = next_front
        maxima.append(max(front))
    assert maxima == [*range(1, 7), *range(6, 18), 17, 17, 17, 17, 17]
    assert set(front) == {17}
    count["template packets"] = 23 * 16


def originals(count):
    for row in CASES:
        f, s, t, q, a, b, H, n, lo, hi = row
        p = Plan(f, s, t, q + 1, q, a, b)
        assert p.lower == lo and raw(p) == (hi, H, a, b, n)
        assert p in thresholds(hi, H, a, b, n)
        assert decide(hi, H, a, b, n).fits
        assert not decide(lo - 1, H, a, b, n).fits
        if lo != hi:
            assert decide(lo, H, a, b, n) is None
        else:
            nearby(p, count)
        inspect(p, count)
        print("board", row, "saving", t - p.upper_cost, flush=True)
    p = Plan(4, 5, 53, 7, 6, 205, 239)
    assert (p.lower - 1) * p.height - p.count * p.a * p.b == 5175
    assert p.cycle_cost == 36 and not exact(4, 5) and second_exact(4, 5)


def strict(count):
    R = Random(5968121)
    trials = []
    for f in range(2, 47):
        for s in range(f, 6 * f + 2):
            if not second(f, s):
                continue
            k, b, j = second(f, s)
            g, d = second_ratio(f, s)
            assert b * g >= j * d and (d * d + g * g - (k + 1) * d * g) <= 1
            for t in (1, k, f * f, R.randint(1, 50 * f), (k - 1) * (s + f - 2)):
                P = example(f, s, t, q=s + 1)
                assert P.lower <= P.upper and (
                    not second_exact(f, s) or P.upper - P.lower <= 1
                )
                assert P in thresholds(*raw(P))
                if second_exact(f, s) and (
                    b % (b - j) == 0 or t == (k - 1) * (s + f - 2)
                ):
                    assert P.minimum is not None
                assert sum(g.copies * g.size(k) for g in pieces(f, s, t)) <= t
                count["second count decisions"] += 1
                for u in pieces(f, s, t):
                    if u.auxiliary:
                        assert u.d * u.d + u.g * u.g - (k + 1) * u.d * u.g <= 1
                        _, gap, _, _ = coefficients(u.d, u.g, b, j)
                        if gap and t <= 115 and P.block_cost <= P.cycle_cost:
                            trials.append(P)
    for P in R.sample(trials, min(8, len(trials))):
        inspect(P, count)
        count["second type stretched replays"] += 1


def giant(count):
    m = 2**188
    for f, s, t in [
        (m + 2, 2 * m + 1, 6 * m + 2),
        (2 * m + 2, 6 * m + 2, 12 * m + 6),
        (4, (m + 2) * 3 - 1, (m + 2) * 100),
    ]:
        P = example(f, s, t, q=s + 1)
        assert verify(*raw(P), P) and read(*raw(P), encode(*raw(P), P)) == P
        for j in (0, 1, P.count // 3, P.count // 2, P.count - 1):
            x, y, w, h = P.tile(j)
            assert 0 <= x and x + w <= P.upper and 0 <= y and y + h <= P.height
            assert {w, h} == {P.a, P.b}
            count["large lookups"] += 1
        print(
            "large count and width bits",
            P.count.bit_length(),
            P.upper.bit_length(),
            "pieces",
            len(tuple(pieces(f, s, t))),
            flush=True,
        )


if __name__ == "__main__":
    counts = Counter()
    figures(counts)
    template(counts)
    originals(counts)
    strict(counts)
    giant(counts)
    print(dict(counts))
