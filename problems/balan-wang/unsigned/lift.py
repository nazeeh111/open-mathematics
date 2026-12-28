"""Build real sensing arrays from tables of approximate absolute minors.

No numerical optimizer or floating point is needed. Entries in every layer
are positive integers in lexicographic subset order. Column directions in
the output are orthogonal. Divide each column by its Euclidean length.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from records import rational_text, read_file, write_once


def need(condition, why):
    if not condition:
        raise ValueError(why)


def masks(n, r):
    for labels in combinations(range(n), r):
        yield sum(1 << i for i in labels)


def read(record):
    need(
        type(record) is dict
        and set(record) == {"version", "n", "rank", "layers"}
        and record["version"] == "absolute-1",
        "invalid table header",
    )
    n, m, t = record["n"], record["rank"], record["layers"]
    need(type(n) is int and n >= 4 and type(t) is dict, "row count or layers")
    if m == "flag":
        need(n >= 5, "at least five labels required")
        need(len(t) == n + 1, "every size is required")
        sizes = range(n + 1)
    else:
        need(type(m) is int and 2 <= m <= n - 2, "rank")
        sizes = [m]
    need(set(t) == {str(r) for r in sizes}, "unexpected layers")
    p = {}
    for r in sizes:
        a = t[str(r)]
        need(
            type(a) is list
            and len(a) == comb(n, r)
            and all(type(z) is int and z > 0 for z in a),
            f"expected positive integers in layer {r}",
        )
        p.update(zip(masks(n, r), a, strict=True))
    return n, m, p


def available(n, S):
    return [1 << j for j in range(n) if not S >> j & 1]


def certify(record):
    n, m, p = read(record)
    flag = m == "flag"
    width = Fraction(1)
    for r in range(1, n) if flag else [m]:
        for S in masks(n, r - 1):
            a = [p[S | i] for i in available(n, S)]
            width = max(width, Fraction(max(a), min(a)))
    top, bottom = 0, 1
    tests = 0
    for s in range(n - 2) if flag else [m - 2]:
        for S in masks(n, s):
            for labels in combinations(available(n, S), 3 if flag else 4):
                if flag:
                    i, j, k = labels
                    a, b, c = (
                        p[S | i] * p[S | j | k],
                        p[S | j] * p[S | i | k],
                        p[S | k] * p[S | i | j],
                    )
                else:
                    i, j, k, l = labels
                    a, b, c = (
                        p[S | i | j] * p[S | k | l],
                        p[S | i | k] * p[S | j | l],
                        p[S | i | l] * p[S | j | k],
                    )
                high = max(a, b, c)
                miss = abs(2 * high - a - b - c)
                if miss * bottom > high * top:
                    top, bottom = miss, high
                tests += 1
    error = Fraction(top, bottom)
    if flag:
        cost = 10000 * n**3 * width**6 * error
    elif n == 2 * m - 1:
        cost = 100 * m**3 * width**2 * error
    else:
        cost = 100 * n**3 * width**2 * error
    need(cost <= 1, "local errors exceed the sufficient tolerance")
    # A common, slightly conservative form of the score floor.
    return (
        n,
        m,
        p,
        dict(
            width=rational_text(width),
            error=rational_text(error),
            test_count=tests,
            tolerance_used=rational_text(cost),
            floor=rational_text(1 / (3 * n * width)),
        ),
    )


def chart(n, base, p):
    """An integer matrix. Its base block is p[base] times the identity."""
    B = sum(1 << i for i in base)
    out = [i for i in range(n) if B >> i & 1 == 0]
    a = 1 << base[0]
    i = 1 << out[0]
    C = [[0] * len(base) for _ in range(n)]
    for t, label in enumerate(base):
        C[label][t] = p[B]
        b = 1 << label
        for row in out:
            j = 1 << row
            v = p[B ^ b ^ j]
            if a != b and i != j:
                w = p[B] * p[B ^ a ^ b ^ i ^ j]
                u = p[B ^ a ^ i] * p[B ^ b ^ j]
                z = p[B ^ a ^ j] * p[B ^ b ^ i]
                need(2 * max(w, z, u) > w + z + u - min(w, z, u), "ambiguous sign")
                if w > max(u, z):
                    v = -v
            C[row][t] = v
    return C


def sign(x):
    need(x != 0, "pivot vanished")
    return 1 if x > 0 else -1


def alignment(n, r, p, old, new):
    """Match the row signs of two successive charts using an extra label."""
    star = 1 << n
    B = (1 << r) - 1
    nextB = (1 << (r + 1)) - 1
    q = {J | star: p[J] * p[nextB] for J in masks(n, r)}
    q.update({J: p[J] * p[B] for J in masks(n, r + 1)})
    Z = chart(n + 1, [*range(r), n], q)
    need(
        all(Z[i][k] == old[i][k] * p[nextB] for i in range(n) for k in range(r)),
        "old chart mismatch",
    )
    # Pivot out the extra label. Only the signs of the new exterior
    # entries are needed. The denominator of the pivot is positive.
    need(Z[r][r] > 0, "pivot")
    rows = [
        [sign(Z[r][r] * Z[i][k] - Z[i][r] * Z[r][k]) for k in range(r)]
        + [sign(Z[i][r])]
        for i in range(r + 1, n)
    ]
    ext = [v[0] for v in rows]
    cols = [z * ext[0] for z in rows[0]]
    need(
        all(
            w[k] * cols[k] * ext[j] * new[r + 1 + j][k] > 0
            for j, w in enumerate(rows)
            for k in range(r + 1)
        ),
        "new chart mismatch",
    )
    return cols + ext


def primitive(x):
    g = gcd(*x)
    need(g > 0, "zero vector")
    return [z // g for z in x]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def orthogonalize(rows):
    cols = []
    for column in zip(*rows, strict=True):
        v = primitive(column)
        for w in cols:
            a, b = dot(w, w), dot(w, v)
            v = primitive([a * x - b * y for x, y in zip(v, w, strict=True)])
        cols.append(v)
    return [list(a) for a in zip(*cols, strict=True)]


def normal(rows):
    """Primitive normal to n-1 independent integer rows in dimension n."""
    n = len(rows) + 1
    a = [list(row) for row in rows]
    cols = []
    for i in range(n):
        k = len(cols)
        if k == n - 1:
            break
        pivot = next((j for j in range(k, n - 1) if a[j][i]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        for j in range(n - 1):
            if j != k and a[j][i]:
                u, v = a[k][i], a[j][i]
                a[j] = primitive(
                    [u * x - v * y for x, y in zip(a[j], a[k], strict=True)]
                )
        cols.append(i)
    need(len(cols) == n - 1, "dependent normal equations")
    free = next(i for i in range(n) if i not in cols)
    v = [Fraction(0)] * n
    v[free] = Fraction(1)
    for j, i in enumerate(cols):
        v[i] = Fraction(-a[j][free], a[j][i])
    multiple = 1
    for z in v:
        multiple = multiple * z.denominator // gcd(multiple, z.denominator)
    x = primitive([int(z * multiple) for z in v])
    need(all(dot(x, row) == 0 for row in rows), "normal residual")
    return x


def nested(n, p):
    charts = [None]
    prior = None
    signs = [1] * n
    for r in range(1, n):
        v = chart(n, list(range(r)), p)
        if r > 1:
            step = alignment(n, r - 1, p, prior, v)
            signs = [i * j for i, j in zip(signs, step, strict=True)]
        prior = v
        charts.append([[s * x for x in row] for row, s in zip(v, signs, strict=True)])
    # The direction removed from W_(r+1) is orthogonal to V_r and
    # to all previously removed directions. This uses integer data only.
    removed = []
    for r in reversed(range(n)):
        eqs = removed + list(zip(*charts[r], strict=True)) if r else removed
        removed.append(normal(eqs))
    return [list(t) for t in zip(*reversed(removed), strict=True)]


def lift(record):
    n, m, p, summary = certify(record)
    A = nested(n, p) if m == "flag" else orthogonalize(chart(n, list(range(m)), p))
    return {"version": "lift-1", "rank": m, "rows": A, "summary": summary}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("--out", type=Path, help="Save integer column directions")
    a = parser.parse_args()
    obj = lift(read_file(a.table))
    print(json.dumps(obj["summary"], indent=2))
    if a.out:
        write_once(a.out, obj)
