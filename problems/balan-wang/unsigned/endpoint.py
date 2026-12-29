"""Optimize the worst square block while keeping the best determinant ratio.

The search starts from a coarse decimal point. All conclusions use an
interval fixed point test, 35 matrix comparisons and positive dual weights.
The separate certificate for maximizing the score without the determinant
constraint is also compared. Python standard library only.
"""

import json
import sys
from itertools import combinations
from math import isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "four"))
from exact import SCALE, Interval, interval, det, dot, check_pd, need, solve, transpose
from equilibrium import inverse_guess, contract

J = range(4)
pairs = list(combinations(range(7), 4))
support = [0, 1, 3, 4, 5]
blocks = [(0, 2, 3, 6), (0, 4, 5, 6), (1, 2, 3, 4), (1, 2, 5, 6)]
upper = [(i, j) for i in J for j in J if i <= j]
dimension = 32
radius = 10**30
# H (upper triangle), s, five row weights and four vectors.
# Units of 10^-6. This is a starting point, not an accuracy claim.
start = [
    32740499,
    -18883550,
    -1535412,
    371545,
    32740499,
    -18883550,
    -7607712,
    32740499,
    -11888998,
    32525559,
    32740499,
    51062,
    51062,
    320035,
    257807,
    320035,
    118808,
    58097,
    736762,
    223320,
    658022,
    770627,
    579700,
    357865,
    191042,
    284756,
    112720,
    357865,
    255793,
    -600497,
    -362161,
    -223320,
]


def sqrt(x):
    v = interval(x)
    need(v.lo > 0, "positive root")
    return Interval(isqrt(SCALE * v.lo), 1 + isqrt(SCALE * v.hi))


def mm(A, B):
    return [[dot(x, y) for y in transpose(B)] for x in A]


def inv(A):
    return transpose([solve(A, [int(j == i) for j in J]) for i in J])


def minus(A, B):
    return [
        [a - b for a, b in zip(x, y, strict=True)] for x, y in zip(A, B, strict=True)
    ]


def data():
    phi = (1 + sqrt(5)) / 2
    k = (phi + sqrt(5 + 9 * phi)) / 2
    c = k / phi
    a = 1 + c / phi
    b = (a * k - 1) / c
    d = (k + 1) / phi
    D = [[1, -c, a], [d, -k, b], [a, -k, a], [c, -c, 1]]
    C = [[-t for t in row] for row in transpose(D)] + [
        [interval(int(i == j)) for j in J] for i in J
    ]
    Z = {}
    for B in pairs:
        X = inv([C[i] for i in B])
        Z[B] = mm(X, transpose(X))
    return C, Z


def unpack(x):
    need(len(x) == dimension, "parameter length")
    H = [[0] * 4 for _ in J]
    for h, (i, j) in zip(x[:10], upper, strict=True):
        H[i][j] = H[j][i] = h
    return H, x[10], x[11:16], [x[16 + 4 * t : 20 + 4 * t] for t in J]


def equations(x, C, Z):
    H, s, p, V = unpack(x)
    a = [
        sum(t * C[i][k] * C[i][l] for i, t in zip(support, p, strict=True))
        - sum(w[k] * w[l] for w in V)
        for k, l in upper
    ]
    a.append(sum(p) - 1)
    a.extend(dot(C[i], [dot(row, C[i]) for row in H]) - s for i in support)
    for B, w in zip(blocks, V, strict=True):
        a.extend(dot(row, w) for row in minus(H, Z[B]))
    need(len(a) == dimension, "equation count")
    return a


def derivatives(x, C, Z):
    # Centered differences with step one give the exact derivative of
    # every quadratic. Evaluating both sides on a box encloses it.
    cols = []
    for i in range(dimension):
        u, v = x.copy(), x.copy()
        u[i] += 1
        v[i] -= 1
        cols.append(
            [
                (a - b) / 2
                for a, b in zip(equations(u, C, Z), equations(v, C, Z), strict=True)
            ]
        )
    return transpose(cols)


def midpoint(z):
    return (z.lo + z.hi) // 2


def center(C, Z):
    x = [t * (SCALE // 10**6) for t in start]
    for _ in range(6):
        point = [Interval(t, t) for t in x]
        f = list(map(midpoint, equations(point, C, Z)))
        jac = [list(map(midpoint, row)) for row in derivatives(point, C, Z)]
        B = inverse_guess(jac)
        x = [t - dot(row, f) // SCALE for t, row in zip(x, B, strict=True)]
    return x, B


def certify(C, Z, x, B):
    need(
        len(x) == len(B) == dimension
        and all(type(v) is int for v in x)
        and all(
            len(row) == dimension and all(type(v) is int for v in row) for row in B
        ),
        "Newton data",
    )
    box = [Interval(v - radius, v + radius) for v in x]
    point = [Interval(t, t) for t in x]
    f = equations(point, C, Z)
    jac = derivatives(box, C, Z)
    for i, row in enumerate(B):
        u = [Interval(z, z) for z in row]
        need(2 * abs(dot(u, f)).hi < radius, "center error")
        need(
            2
            * sum(
                abs(interval(int(i == j)) - dot(u, v)).hi
                for j, v in enumerate(transpose(jac))
            )
            < SCALE,
            "contraction",
        )
    H, s, p, V = unpack(box)
    need(s.lo > 0 and all(t.lo > 0 for t in p), "weight or cost")
    need(abs(det(V)).lo > 0, "spanning dual witnesses")
    check_pd(H)
    for i, row in enumerate(C):
        if i not in support:
            need(dot(row, [dot(r, row) for r in H]).hi < s.lo, "row constraint")
    for b in pairs:
        M = minus(H, Z[b])
        if b in blocks:
            check_pd([r[:3] for r in M[:3]])
            need(abs(V[blocks.index(b)][-1]).lo > 0, "null direction")
        else:
            check_pd(M)
    return H, s


def risk(C, H, s):
    A = mm(inv(mm(transpose(C), C)), inv(H))
    return s * sum(A[i][i] for i in J) / 4


def prior():
    record = json.loads((BASE.parent / "four/certificates/class-06.json").read_bytes())
    need(
        record["blocks"] == [2, 5, 8, 12, 13, 17, 20, 24, 28], "wrong comparison system"
    )
    A, t, *_ = contract([pairs[i] for i in record["blocks"]], record["center"])
    w = [abs(det([A[i] for i in b])) for b in pairs]
    ratios = [
        a / b
        for i, a in enumerate(w)
        for j, b in enumerate(w)
        if len(set(pairs[i]).intersection(pairs[j])) == 3
    ]
    k = Interval(max(r.lo for r in ratios), max(r.hi for r in ratios))
    G = inv(mm(transpose(A), A))
    return A, t, k, sum(G[i][i] for i in J) / 4


def interval_units(x, places=12):
    d = 10**places
    low = x.lo * d // SCALE
    high = 1 + x.hi * d // SCALE
    need(low * SCALE < x.lo * d and high == low + 1, "undecided endpoint")
    return low, high


def main():
    C, Z = data()
    x, B = center(C, Z)
    H, s = certify(C, Z, x, B)
    a = 1 / sqrt(s)
    need(
        interval_units(a, 14) == (17476616349807, 17476616349808),
        "score at minimum ratio",
    )
    cap = risk(C, H, s)
    _, opt, k, other = prior()
    need(
        interval_units(opt, 14) == (18452481556396, 18452481556397),
        "unrestricted score",
    )
    for label, v in [
        ("cost", s),
        ("constrained omega", a),
        ("constrained J", cap),
        ("unrestricted omega", opt),
        ("unrestricted K", k),
        ("unrestricted J", other),
    ]:
        print(label, interval_units(v), "in units 10^-12")
    return H, s


if __name__ == "__main__":
    main()
