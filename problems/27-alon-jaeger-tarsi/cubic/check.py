"""Inclusive orbit sums for the five- and six-row checks. Integer arithmetic.
The character polynomial and the last-coordinate classes are from incidence/check.py.
"""

import json
import sys
from functools import lru_cache
from math import comb
from pathlib import Path


def ensure(cond, message):
    if not cond:
        raise ArithmeticError(message)


def classes(s, r, t):
    for i in range(s + 1):
        for j in range(r + 1):
            for h in range(t + 1):
                for a in range(h + 1):
                    b = h - a
                    if a >= b:
                        yield i, j, a, b, 0
                    yield i, j, a, b, 1


def possible(s, r, t, w, rank):
    v = [1] * s + [2] * t + [w] * r
    return (len(v) <= rank or sum(v[: rank + 1]) >= 8) and (
        len(v) <= rank + 1 or sum(v[: rank + 2]) >= 12
    )


# A circular character value is a vector of its integer coefficients
# at 1, w, ..., w^4 for w a primitive fifth root of unity.
@lru_cache(None)
def polynomial(t, a, b):
    p = {(0, 0): [1, 0, 0, 0, 0]}
    for y in [1] * a + [2] * b + [0] * (t - a - b):
        q = {}
        for (r, h), w in p.items():
            for x in (0, 1, -1, 2, -2):
                target = q.setdefault((r + (abs(x) == 1), h + (abs(x) == 2)), [0] * 5)
                for j, v in enumerate(w):
                    target[(j + x * y) % 5] += v
        p = q
    return p


@lru_cache(None)
def kraw(s, x, i):
    return sum(
        (-1) ** r * 4 ** (x - r) * comb(i, r) * comb(s - i, x - r) for r in range(x + 1)
    )


@lru_cache(None)
def circle(t, p, q, r, a, b, z):
    freq = polynomial(t, a, b)
    v = [0] * 5
    if r == 0:
        rows = [(p, q, 0)]
        if p != q:
            rows.append((q, p, 0))
    else:
        rows = [(p, q, 1), (p, q, -1), (q, p, 2), (q, p, -2)]
    for c, d, h in rows:
        for j, x in enumerate(freq[c, d]):
            v[(j + h * z) % 5] += x
    ensure(len(set(v[1:])) == 1, "nonrational orbit sum")
    return v[0] - v[1]


def transform(s, r, t, out, source):
    i, j, a, b, z = out
    x, y, p, q, h = source
    return kraw(s, i, x) * kraw(r, j, y) * circle(t, a, b, z, p, q, h)


def verify(path):
    d = json.loads(Path(path).read_text())
    s, r, t, g, w, c = d["case"]
    ensure((s, r, t, g, w, c) in CASES, path)
    rows = set(classes(s, r, t))
    M = d["scale"]
    ensure(type(M) is int and M > 0, M)
    mult = {}
    for v, alpha in d["primal"]:
        k = tuple(v)
        ensure(k in rows and type(alpha) is int, k)
        i, j, a, b, z = k
        ensure(alpha >= 0 or (z == 0 and 0 < i + w * j + 2 * (a + b) < 8), k)
        mult[k] = mult.get(k, 0) - alpha
    for a in range(t + 1):
        k = (s, r, a, 0, 1)
        mult[k] = mult.get(k, 0) + M
    residual = {}
    for v in rows:
        i, j, a, b, z = v
        if i + j + a + b == 0:
            if z:
                continue
        else:
            if i + j + a + b < g and not (s == 3 and i == 3):
                continue
            if not possible(s - i, r - j, t - a - b, w, c - 1):
                continue
        residual[v] = sum(u * transform(s, r, t, k, v) for k, u in mult.items())
    first = residual.pop((0, 0, 0, 0, 0))
    least = min(residual.values())
    n = first + (5**c - 1) * least
    ensure(n == d["lower"] and n > 0, (path, first, least, n, d["lower"]))
    print(
        path,
        len(rows),
        len(residual) + 1,
        first,
        least,
        n,
        "at least",
        (n + 4 * 5**c * M - 1) // (4 * 5**c * M),
    )
    return (s, r, t, g, w, c)


CASES = {
    (1, 3, 11, 6, 2, 6),
    (0, 3, 8, 5, 2, 5),
    (2, 3, 9, 5, 2, 6),
    (2, 2, 6, 2, 2, 5),
    (3, 3, 7, 4, 2, 6),
}
if __name__ == "__main__":
    files = sys.argv[1:] or [
        "double.json",
        "two.json",
        "one6.json",
        "two6.json",
        "three6.json",
    ]
    seen = {verify(path) for path in files}
    if len(sys.argv) == 1:
        ensure(seen == CASES, seen)
