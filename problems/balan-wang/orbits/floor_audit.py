"""Replay constrained scores and dual probes with rational column forms.

Uses the independent score calculation in audit.py. Can compare the input array
and requested proportion of the tight bound to the intended experiment.
"""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from audit import certify_positive, gram, inner, read, require, test_scores, weighted


def check(r, ratio=None):
    fields = {
        "format",
        "rows",
        "map",
        "dual_map",
        "floor",
        "after",
        "den",
        "upper",
        "contacts",
        "full",
    }
    require(
        type(r) is dict and set(r) == fields and r["format"] == "bw-floor-v1", "format"
    )
    rows = r["rows"]
    n = len(rows)
    m = (n + 1) // 2

    def vector(v):
        return (
            type(v) is list
            and len(v) == m
            and all(type(x) is int for x in v)
            and any(v)
        )

    require(
        type(rows) is list and n == 2 * m - 1 and m >= 2 and all(map(vector, rows)),
        "rows",
    )

    def transform(g):
        require(type(g) is list and len(g) == m and all(map(vector, g)), "basis")
        require(certify_positive([[inner(x, y) for x in g] for y in g]), "rank")
        cols = list(zip(*g, strict=True))
        z = [[inner(row, col) for col in cols] for row in rows]
        require(all(map(vector, z)), "transformed rows")
        return z

    x = transform(r["map"])
    y = transform(r["dual_map"])
    num, den = r["floor"]
    h, d = r["upper"], r["den"]
    require(
        all(type(t) is int and t > 0 for t in [num, den, h, d]) and num * m < den * n,
        "thresholds",
    )
    a = Fraction(num, den)
    if ratio is not None:
        require(a * m / n == ratio, "different floor")
    F = [[-a if i == j else 0 for j in range(m)] for i in range(m)]
    for row in x:
        weighted(F, gram(row), Fraction(1, inner(row, row)))
    T = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    require(
        type(r["contacts"]) is list
        and len(r["contacts"]) > 0
        and type(r["full"]) is list,
        "test lists",
    )
    for key, size, bound in [("contacts", m, Fraction(h, d) ** 2), ("full", n, a)]:
        for B, w, u in r[key]:
            require(
                type(B) is list
                and len(B) == size
                and B == sorted(set(B))
                and all(type(i) is int and i in range(n) for i in B),
                "block",
            )
            require(vector(u) and type(w) is int and w > 0, "probe")
            weighted(T, gram(u), w * bound)
            for j in B:
                proj = [b * Fraction(inner(y[j], u), inner(y[j], y[j])) for b in y[j]]
                weighted(T, gram(proj), -w)
    for mat in (F, T):
        # Compute positive pivots of the rational Schur complements.
        for j in range(m):
            pivot = mat[j][j]
            require(pivot > 0, "spectral constraint or mixture")
            for k in range(j + 1, m):
                for l in range(j + 1, m):
                    mat[k][l] -= mat[k][j] * mat[j][l] / pivot
    return test_scores(x, r["after"], d)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path, nargs="+")
    parser.add_argument("--sources", type=Path)
    parser.add_argument("--ratio", type=Fraction)
    args = parser.parse_args()
    total = 0
    for path in args.certificates:
        r = read(path)
        if args.sources:
            source = read(args.sources / path.name)
            require(
                json.dumps(r["rows"]) == json.dumps(source["rows"]), "source mismatch"
            )
        count = check(r, args.ratio)
        total += count
        print(
            path, count, "blocks, full bound and constrained upper verified", flush=True
        )
    print(total, "blocks in total")
