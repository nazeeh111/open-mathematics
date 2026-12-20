"""Rank-nine support certificate, integer arithmetic only."""

import json
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path


def require(c, e):
    if not c:
        raise ArithmeticError(e)


@lru_cache(None)
def kraw(n, i, j):
    return sum(
        (-1) ** l * 4 ** (i - l) * comb(j, l) * comb(n - j, i - l) for l in range(i + 1)
    )


def tuples(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for b in tuples(n - i, k - 1):
            yield (i,) + b


@lru_cache(None)
def canon(h, translate):
    return min(
        tuple(h[(a * i + b) % 5] for i in range(5))
        for a in range(1, 5)
        for b in range(5 if translate else 1)
    )


def classes(primal):
    return sorted(
        {
            canon(c, primal)
            for c in tuples(8, 5)
            if primal or sum(i * v for i, v in enumerate(c)) % 5 == 0
        }
    )


@lru_cache(None)
def transform(v):
    # Track the histogram and dot product after each successive letter.
    f = {((0, 0, 0, 0, 0), 0): 1}
    for t, r in enumerate(v):
        for _ in range(r):
            out = Counter()
            for (h, z), a in f.items():
                for i in range(5):
                    nxt = list(h)
                    nxt[i] += 1
                    out[tuple(nxt), (z + t * i) % 5] += a
            f = out
    g = Counter()
    for (h, z), a in f.items():
        g[canon(h, True), z] += a
    result = {}
    for c in classes(True):
        require(len({g[c, r] for r in range(1, 5)}) == 1, c)
        result[c] = g[c, 0] - g[c, 1]
    return result


def ordinary():
    mult = [
        0,
        -447018716710,
        -236691304348,
        -117891304348,
        -54412188777,
        -22752818035,
        -8304598662,
        -2460386473,
        -484702093,
        0,
        41093769,
        12486065,
        0,
        0,
        647219,
        0,
        0,
        210578,
        0,
        2687972,
        0,
    ]
    require(all(v >= 0 for v in mult[9:]), mult)

    def residual(j):
        return 10**8 * kraw(21, 21, j) - sum(
            v * kraw(21, i, j) for i, v in enumerate(mult)
        )

    num = residual(0) + (5**12 - 1) * min(residual(j) for j in range(5, 22))
    require(num == 25967313867443535800, num)
    print("Distance nine, positive numerator", num)


def audit():
    d = json.loads(Path(__file__).with_name("rainbow.json").read_text())
    M = d["scale"]
    require(type(M) is int and M == 10**8, M)
    T = classes(True)
    W = classes(False)
    require(len(T) == len(W) == 30, T)
    a = Counter({(13, h): M for h in T if min(h) == 0})
    for i, u, v in d["primal"]:
        h = tuple(u)
        require(h in T and 0 <= i <= 13 and type(v) is int, (i, h))
        # A constant active word and zero inactive part is a possible type.
        absent = (i == 0 and max(h) < 8) or (i > 0 and (i < 4 or i < max(h)))
        require(absent or v >= 0, (i, h, v))
        a[i, h] -= v
    c = d["limits"]
    fixed = d["inactive"]
    require(
        type(fixed) is int
        and len(c) == 3
        and all(type(b) is int and b >= 0 for b in c),
        c,
    )
    residual = {}
    for i in range(14):
        for v in W:
            j = 8 - v[0]
            if 0 < i + j < 5:
                continue
            p = transform(v)
            R = sum(kraw(13, k, i) * p[u] * w for (k, u), w in a.items())
            R += (
                c[0] * (i == 0)
                + c[1] * (i == 1)
                + c[2] * (i == 0 and j == 5)
                - fixed * (j == 0)
            )
            residual[i, v] = R
    r0 = residual.pop((0, (8, 0, 0, 0, 0)))
    least = min(residual.values())
    require((r0, least) == (250948059032716942114, -685784974460), (r0, least))
    print("Orbit counts", len(T), len(W), "origin", r0, "minimum", least)
    for r, h in enumerate(((25, 0, 12), (5, 40, 4), (1, 20, 0)), 6):
        num = r0 + (5**12 - 1) * least + fixed * 5**5 - sum(u * v for u, v in zip(c, h))
        require(num > 0, (r, num))
        print("Active rank", r, "positive numerator", num)


if __name__ == "__main__":
    ordinary()
    audit()
