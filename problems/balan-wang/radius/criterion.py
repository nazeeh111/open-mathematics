"""Exact verification of the optimum for independent channel errors, m=4."""

import argparse
import json
import sys
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "criteria"))
import check as previous
import patterns
import systems
from exact import RADIUS, SCALE, Interval, check_pd, det, dot, need, solve, transpose
from verify import (
    BASES,
    complete,
    decimal,
    plucker,
    signed_ratio,
    square,
    valid_indices,
)

VERSION = "row-radius-v1"
CORNERS = [(1,) + y for y in product((1, -1), repeat=3)]


def layout(q):
    it = iter(range(30 + 9 * q))
    x = [[next(it) if j <= i else None for j in range(4)] for i in range(7)]
    t = next(it)
    u = [[next(it) for _ in range(4)] for _ in range(q)]
    v = [[next(it) for _ in range(4)] for _ in range(q)]
    w = [next(it) for _ in range(q)]
    b = [next(it) for _ in range(7)]
    need(next(it, None) is None, "variable count")
    return x, t, u, v, w, b


def unpack(q, z):
    def value(i):
        if isinstance(i, list):
            return [value(a) for a in i]
        return 0 if i is None else z[i]

    return tuple(value(i) for i in layout(q))


def equations(ids, sgn):
    x, t, u, v, w, b = layout(len(ids))
    blocks = [BASES[i] for i in ids]
    rows = [[(1, l, l) for l in a] + [(-1,)] for a in x]
    rows.append([(1, j) for j in w] + [(-1,)])
    for l, block in enumerate(blocks):
        rows.append([(1, j, j) for j in u[l]] + [(-1,)])
        for k, i in enumerate(block):
            rows.append([(1, x[i][j], u[l][j]) for j in range(4)] + [(-sgn[l][k], t)])
        for j in range(4):
            rows.append(
                [(1, x[i][j], v[l][k]) for k, i in enumerate(block)]
                + [(-1, t, u[l][j])]
            )
    for i in range(7):
        for j in range(min(i + 1, 4)):
            rows.append(
                [
                    (1, w[l], v[l][s.index(i)], u[l][j])
                    for l, s in enumerate(blocks)
                    if i in s
                ]
                + [(-1, b[i], x[i][j])]
            )
    return [[mon for mon in row if None not in mon] for row in rows]


def isolate(ids, sgn, z):
    eq = equations(ids, sgn)
    f, jac = systems.evaluate(eq, z)
    need(max(map(abs, z)) + RADIUS <= 4 * SCALE, "derivative box")
    inv = systems.invert(jac)
    cols = [[(j, k) for j, k in enumerate(col) if k] for col in transpose(jac)]
    lip = [sum(abs(mon[0]) * (0, 0, 2, 24)[len(mon) - 1] for mon in row) for row in eq]
    for i, row in enumerate(inv):
        error = abs(dot(row, f))
        need(2 * error < RADIUS * SCALE**3, "insufficient root precision")
        defect = sum(
            abs((SCALE**3 if i == j else 0) - sum(row[k] * v for k, v in col))
            for j, col in enumerate(cols)
        )
        change = RADIUS * SCALE * sum(abs(a) * v for a, v in zip(row, lip, strict=True))
        need(2 * (defect + change) < SCALE**3, "no contraction")
    return unpack(len(ids), [Interval(a - RADIUS, a + RADIUS) for a in z])


def comparison(x, t, u, w, b, ids, sgn, p):
    d = [v / t for v in b]
    need(all(z.lo > 0 for z in d + w), "positive weights")
    r = [
        [
            sum(w[l] * s * y for l, (s, y) in enumerate(zip(a, c, strict=True)))
            for c in transpose(u)
        ]
        for a in transpose(u)
    ]
    check_pd(r)
    g, gram = [0] * 35, square(35)
    for l, idx in enumerate(ids):
        direction = solve(r, u[l])
        for j in range(7):
            if j in BASES[idx]:
                continue
            test = w[l] * d[j] * dot(x[j], direction)
            for k in range(4):
                new, ratio = signed_ratio(p, idx, j, k)
                coeff = test * sgn[l][k] * ratio
                need(coeff.lo > 0, "nonpositive comparison coefficient")
                factor = previous.scalar(ratio * ratio / (t * t))
                g[new] += coeff
                g[idx] -= coeff
                for a, sa in ((idx, -1), (new, 1)):
                    for c, sc in ((idx, -1), (new, 1)):
                        gram[a][c] += sa * sc * coeff * factor
    return g, gram


def check(rec):
    need(rec["format"] == VERSION, "format")
    ids = rec["blocks"]
    signs = rec["signs"]
    need(
        type(ids) is list and ids and valid_indices(ids, 35, len(ids)), "block indices"
    )
    need(type(signs) is list and len(ids) == len(signs), "corner count")
    for a in signs:
        need(
            type(a) is list and tuple(a) in CORNERS and all(type(k) is int for k in a),
            "corner signs",
        )
    x, t, u, _v, w, b = isolate(ids, signs, rec["center"])
    need(
        t.lo > 0 and all(x[i][i].sign() for i in range(4)),
        "nonpositive value or degenerate gauge",
    )
    p = []
    for idx, block in enumerate(BASES):
        mat = [x[i] for i in block]
        p.append(det(mat))
        for corner in CORNERS:
            if idx in ids and corner == tuple(signs[ids.index(idx)]):
                continue
            z = solve(mat, corner)
            need((1 - t * t * dot(z, z)).lo > 0, "nonactive corner")
    signs_of_minors = tuple(z.sign() for z in p)
    g, gram = comparison(x, t, u, w, b, ids, signs, p)
    complete(g, gram, plucker(p), rec)
    return t, patterns.complement(signs_of_minors)


# Table entries are truncated downward to twelve decimal places.
TABLE = [
    (12, 7, 79416801848),
    (84, 7, 70340127998),
    (168, 8, 79390491922),
    (84, 7, 64464309046),
    (84, 9, 83072290609),
    (84, 8, 76822248366),
    (84, 11, 94862714353),
    (168, 8, 70995828282),
    (28, 9, 88050752167),
    (56, 7, 61227821585),
    (56, 9, 80200600605),
]


def check_display(k, rec, t, size):
    count, q, z = TABLE[k]
    need((size, len(rec["blocks"])) == (count, q), "table count")
    need(z * SCALE <= 10**12 * t.lo and 10**12 * t.hi < (z + 1) * SCALE, "table score")
    if k == 6:
        need(
            sorted(rec["blocks"]) == [2, 5, 8, 12, 13, 17, 20, 24, 28, 33, 34],
            "winning set",
        )
        need(
            94862714353181996 * SCALE < 10**18 * t.lo
            and 10**18 * t.hi < 94862714353181997 * SCALE,
            "winning interval",
        )


def run(folder):
    uncovered = patterns.candidates()
    need(len(uncovered) == 908, "normalized sign count")
    results = []
    for k in range(11):
        rec = json.loads((folder / f"class-{k:02}.json").read_text())
        t, sgn = check(rec)
        group = set(patterns.normalforms(sgn))
        need(group and group <= uncovered, "missing class or overlap")
        check_display(k, rec, t, len(group))
        uncovered -= group
        results.append(t)
        print(
            k, len(group), len(rec["blocks"]), decimal(t.lo), decimal(t.hi), flush=True
        )
    need(
        not uncovered
        and all(v.hi < results[6].lo for l, v in enumerate(results) if l != 6),
        "winner",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--folder", type=Path, default=Path(__file__).resolve().parent / "certificates"
    )
    run(parser.parse_args().folder)
