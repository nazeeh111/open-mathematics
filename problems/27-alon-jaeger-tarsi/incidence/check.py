"""Inclusive orbit sums for the five- and eight-row checks. Integer arithmetic.
The character polynomial and the last-coordinate classes are from pivots/verify7.py.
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


def choose(n, k):
    return 0 if k < 0 else comb(n, k)


def bound(s, t, key):
    # Projective incidence bounds are multiplied by four.
    if s == 8:
        if key == "pp":
            return 16, lambda i, j, z: int(i == 2 and j <= 3)
        if key == "zero":
            return 4, lambda i, j, z: int(i == 3 and j == 0 and z == 0)
        if key == "triple":
            return 72, lambda i, j, z: int(i == 3 and j <= 2)
    if s == 7:
        if key == "near":
            return 8, lambda i, j, z: int(i == 1 and j <= 5) + int(i == 1 and j <= 4)
        if key == "total2":
            return (
                48,
                lambda i, j, z: (
                    int(i == 2 and j <= 3)
                    + int(i == 2 and j <= 2)
                    + 3 * int(i == 1 and j <= 4)
                ),
            )
        if key == "fourTwo":
            return 84, lambda i, j, z: int(i == 2 and j <= 4)
        if key == "joint":
            return (
                280,
                lambda i, j, z: (5 * int(i == 2) + 4 * int(i == 3)) * int(j <= 2),
            )
        if key == "mix":
            return (
                24,
                lambda i, j, z: int(i == 2 and j <= 2) + 3 * int(i == 1 and j <= 4),
            )
        if key == "pure":
            return 24, lambda i, j, z: int(j == 0 and i > 0)
        if key == "jone":
            return 100, lambda i, j, z: int(j == 1)
    ensure(isinstance(key, list) and len(key) == 3, key)
    x, y, m = key
    ensure(0 <= x <= s and 0 <= y <= t and 0 <= m < 8, key)
    ensure(m >= x + y - 2 or not possible(s - x, 0, t - y, 2, 7 - m), key)
    return 5**m * comb(s, x) * comb(
        t, y
    ), lambda i, j, z: choose(s - i, x - i) * choose(t - j, y - j)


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
    cost = 0
    bounds = []
    for key, beta in d["bounds"]:
        ensure(c == 8 and type(beta) is int and beta >= 0, key)
        h, entry = bound(s, t, key)
        cost += h * beta
        bounds.append((entry, beta))
    residual = {}
    for v in rows:
        i, j, a, b, z = v
        if i + j + a + b == 0:
            if z:
                continue
        else:
            if i + j + a + b < g or not possible(s - i, r - j, t - a - b, w, c - 1):
                continue
            if c == 8 and (
                (i == 2 and a + b <= 1) or (s == 7 and i == 1 and a + b <= 2)
            ):
                continue
            if s == 7 and i == 3 and a + b == 0 and z == 0:
                continue
        residual[v] = sum(u * transform(s, r, t, k, v) for k, u in mult.items()) + sum(
            h * entry(i, a + b, z) for entry, h in bounds
        )
    first = residual.pop((0, 0, 0, 0, 0))
    least = min(residual.values())
    n = first + (5**c - 1) * least - cost
    ensure(n == d["lower"] and n > 0, (path, first, least, cost, n, d["lower"]))
    print(
        path,
        len(rows),
        len(residual) + 1,
        first,
        least,
        cost,
        n,
        "at least",
        (n + 4 * 5**c * M - 1) // (4 * 5**c * M),
    )
    return (s, r, t, g, w, c)


CASES = {
    (0, 3, 9, 4, 2, 5),
    (2, 0, 9, 3, 2, 5),
    (1, 2, 8, 3, 2, 5),
    (2, 1, 8, 3, 3, 5),
    (8, 0, 10, 3, 2, 8),
    (7, 0, 12, 3, 2, 8),
}
if __name__ == "__main__":
    files = sys.argv[1:] or [
        "f0.json",
        "f1.json",
        "f2.json",
        "f3.json",
        "eight.json",
        "seven.json",
    ]
    seen = {verify(path) for path in files}
    if len(sys.argv) == 1:
        ensure(seen == CASES, seen)
