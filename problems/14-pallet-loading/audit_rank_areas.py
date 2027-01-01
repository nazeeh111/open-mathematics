"""Verify the signed-area estimate on tiled staircases with a common interior column."""

from collections import Counter
from itertools import pairwise
from math import gcd
from random import Random


def need(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def ranks(levels, a, b):
    # Use integer arithmetic in units of 1/(len(I) len(J)).
    P = a * b
    labels = {}
    for x in levels:
        i = x * pow(a, -1, b) % b
        j = x * pow(b, -1, a) % a
        n, r = divmod(x - i * a - j * b, P)
        need(r == 0)
        labels[x] = (i, j, n)
    I = sorted({i for i, j, n in labels.values()})
    J = sorted({j for i, j, n in labels.values()})
    d = len(I) * len(J)
    z = {
        x: I.index(i) * len(J) + J.index(j) * len(I) + n * d
        for x, (i, j, n) in labels.items()
    }
    need(all(abs(P * z[x] - x * d) < 2 * P * d for x in levels))
    return d, z


def check(a, b, rows, stats):
    P = a * b
    X = sorted({x for l, r, y, t in rows for x in (l, r)})
    Y = sorted({h for l, r, y, t in rows for h in (y, t)})
    need(X[0] == Y[0] == 0)
    k = len(X) + len(Y)
    sx, Xr = ranks(X, a, b)
    sy, Yr = ranks(Y, a, b)
    grids = 0
    signed = 0
    neg = zero = 0
    for l, r, y, t in rows:
        dx = Xr[r] - Xr[l]
        dy = Yr[t] - Yr[y]
        need(dx * k >= sx and dy * k >= sy)
        grids += dx * dy
        for p, q in pairwise(X):
            if not l <= p < q <= r:
                continue
            value = (Xr[q] - Xr[p]) * dy
            signed += value
            neg += value < 0
            zero += value == 0
    xmass = sum(abs(Xr[p] - Xr[q]) for p, q in pairwise(X))
    ymass = sum(abs(Yr[p] - Yr[q]) for p, q in pairwise(Y))
    need(len(rows) * sx * sy <= grids * k * k and grids == signed <= xmass * ymass)
    need(xmass * P <= (X[-1] + 4 * k * P) * sx)
    need(ymass * P <= (Y[-1] + 4 * k * P) * sy)
    if neg and not stats["negative areas"]:
        print("First reversal", a, b, rows)
        print("X levels", X, "rank numerators", [Xr[x] for x in X], "denominator", sx)
    stats["masks"] += 1
    stats["grids"] += len(rows)
    stats["negative areas"] += neg
    stats["zero areas"] += zero


def trials():
    stats = Counter()
    rng = Random(141005)
    for a in range(1, 10):
        for b in range(a + 1, 18):
            if gcd(a, b) != 1:
                continue
            for _ in range(24):
                y = 0
                raw = []
                for j in range(rng.randrange(3, 11)):
                    u, v = rng.choice(((a, b), (b, a)))
                    span = rng.randrange(1, 4) * u
                    x = -rng.randrange(span)
                    top = y + rng.randrange(1, 4) * v
                    raw.append((x, x + span, y, top))
                    y = top
                left = min(x for x, r, y, t in raw)
                rows = [(l - left, r - left, d, t) for l, r, d, t in raw]
                check(a, b, rows, stats)
    need(stats["negative areas"] > 0 and stats["zero areas"] > 0)
    print("PASS", dict(stats))


if __name__ == "__main__":
    trials()
