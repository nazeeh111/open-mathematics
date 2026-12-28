"""Exact score bracket under a lower bound on the full array's frame operator."""

import argparse
from math import prod
from pathlib import Path

from verify import (
    certificate,
    direct_score,
    ingredients,
    multiply,
    need,
    positive,
    read,
    vector,
    weighted_sum,
)


def form(rows, contacts, extra):
    scale, S, T = ingredients(rows, contacts)
    m = len(rows[0])
    if extra:
        scale2, F, W = ingredients(rows, extra, full=True)
        need(scale == scale2, "different common denominator")
        T = [
            [x + y for x, y in zip(r, s, strict=True)]
            for r, s in zip(T, W, strict=True)
        ]
    else:
        F = [[0] * m for _ in range(m)]
    return scale, S, F, T


def upper(data, h, d, a):
    scale, S, F, T = data
    u, v = a
    return positive(
        [
            [
                scale * (h * h * v * x + d * d * u * y) - d * d * v * z
                for x, y, z in zip(r, s, t, strict=True)
            ]
            for r, s, t in zip(S, F, T, strict=True)
        ]
    )


def lower(rows, a):
    u, v = a
    squares = [sum(x * x for x in r) for r in rows]
    k = prod(squares)
    need(k > 0, "zero lower row")
    gram = weighted_sum(rows, [v * (k // f) for f in squares])
    for i, r in enumerate(gram):
        r[i] -= u * k
    return positive(gram)


def verify(r):
    keys = {
        "format",
        "rows",
        "floor",
        "map",
        "dual_map",
        "after",
        "den",
        "upper",
        "contacts",
        "full",
    }
    need(
        type(r) is dict and r.keys() == keys and r["format"] == "bw-floor-v1", "header"
    )
    rows, primal, dual = r["rows"], r["map"], r["dual_map"]
    need(type(rows) is list and rows and type(rows[0]) is list, "rows")
    m = len(rows[0])
    n = len(rows)
    need(
        n == 2 * m - 1 and m >= 2 and all(vector(row, m) for row in rows),
        "critical directions",
    )
    for g in (primal, dual):
        need(
            type(g) is list and len(g) == m and all(vector(row, m) for row in g),
            "right map",
        )
    need(positive(weighted_sum(dual, [1] * m)), "singular dual map")
    a = r["floor"]
    need(vector(a, 2) and a[0] > 0 and n * a[1] > m * a[0], "frame bound")
    X = multiply(rows, primal)
    score = direct_score(certificate(X, r, "after"))
    need(lower(X, a), "full frame bound")
    h, d = r["upper"], r["den"]
    need(type(h) is int and h > r["after"][0] and type(r["full"]) is list, "upper")
    mixture = form(multiply(rows, dual), r["contacts"], r["full"])
    need(upper(mixture, h, d, a), "dual inequality")
    return f"{score}, full eigenvalues > {a[0]}/{a[1]}, constrained optimum < {h}/{d}"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="+")
    for path in p.parse_args().files:
        print(path, verify(read(path)), flush=True)
