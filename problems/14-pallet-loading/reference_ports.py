"""An independent geometric completion for a pair of fixed exterior shuffles.

Every reserved tile entering the strip touches its left or right side.
A single through-tile may be visible from both sides. The check uses
the uniform polynomial-time rectangle tiler on the remaining cells.
"""

from itertools import product
from math import gcd

import stair_reader


def contacts(a, b, where, row, opening):
    y = 0
    limit = a * b
    items = []
    for index, t in enumerate(row):
        if index == sum(opening):
            y += limit
        w, h, phase = (b, a, t) if t >= 0 else (a, b, ~t)
        items.append((where - (where - phase) % w, y, w, h))
        y += h
    return set(items)


def _spans(a, b, D, before, after, H):
    fixed = before | after
    if {r for r in fixed if r[0] <= -1 < r[0] + r[2]} != before:
        return None
    if {r for r in fixed if r[0] <= D < r[0] + r[2]} != after:
        return None
    cells = set(product(range(D), range(H)))
    reservation = set()
    for x, y, w, h in fixed:
        T = (x, y, w, h)
        for i in range(max(0, x), min(D, x + w)):
            reservation.add(T)
            for j in range(y, y + h):
                if (i, j) not in cells:
                    return None
                cells.remove((i, j))
    extra = stair_reader.tile(cells, a, b)
    if extra is None:
        return None
    return reservation | set(extra)


def reference_rows(a, b, D, left, right, start, end):
    if not (2 <= a < b and gcd(a, b) == 1 and D >= 0):
        raise ValueError("dimensions")

    def lists(row, pt):
        if not (
            len(pt) == 2
            and min(pt) >= 0
            and sum(pt) <= len(row)
            and sum(t >= 0 for t in row[: sum(pt)]) == pt[0]
            and all(-a <= t < b for t in row)
        ):
            raise ValueError("invalid opening")
        return tuple(t for t in row if t >= 0), tuple(~t for t in row if t < 0)

    A, B = lists(left, start)
    if (A, B) != lists(right, end):
        return None
    H = len(A) * a + len(B) * b + a * b
    before = contacts(a, b, -1, left, start)
    after = contacts(a, b, D, right, end)
    all_tiles = _spans(a, b, D, before, after, H)
    if all_tiles is None:
        return None
    rows = [[] for _ in range(D)]
    for x, y, w, h in all_tiles:
        code = x % w if w == b else ~(x % w)
        for i in range(max(0, x), min(x + w, D)):
            rows[i].append((y, code))
    return [tuple(c for y, c in sorted(row)) for row in rows]
