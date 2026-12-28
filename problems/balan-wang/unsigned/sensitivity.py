"""Certify the sharp first-order cost of limiting determinant ratios.

Input is the isolated optimum from endpoint.py. All operations that
determine an inequality use integer enclosures. Edges are directed.
"""

from itertools import combinations
from endpoint import (
    SCALE,
    Interval,
    interval,
    need,
    transpose,
    det,
    dot,
    solve,
    support,
    blocks,
    data,
    center,
    certify,
    inv,
    radius,
    unpack,
    interval_units,
)
import patterns

EDGES = [72, 83, 84, 91, 93, 94, 253, 255, 262, 263, 277, 285]
TESTS = [
    0,
    1,
    3,
    5,
    7,
    12,
    19,
    29,
    33,
    38,
    39,
    47,
    50,
    63,
    64,
    68,
    71,
    76,
    79,
    82,
    85,
    100,
]
OTHER = [77, 82, 283, 286]
triples = list(combinations(range(7), 3))
ordered = [(a, b) for a in triples for b in triples if len(set(a) & set(b)) == 2]


def index(B):
    return triples.index(tuple(i for i in range(7) if i not in B))


def change(i):
    a, b = ordered[i]
    return [interval(int(t == a) - int(t == b)) for t in triples]


def jacobian(C):
    # Log minors in the complementary chart [I; D].
    rows = [[interval(int(i == j)) for j in range(3)] for i in range(3)]
    rows.extend([[-C[j][i] for j in range(3)] for i in range(4)])
    p = [abs(det([rows[i] for i in t])) for t in triples]
    need(all(v.lo > 0 for v in p), "minor")
    J = []
    for h, eq in enumerate(patterns.relations()):
        v = sorted(
            [(p[i] * p[j], i, j) for (i, _), (j, _), _ in eq], key=lambda u: -u[0].lo
        )
        (l, a, b), (s, c, d), (t, e, f) = v
        need(
            l.lo > max(s.hi, t.hi) and (l - s - t).lo <= 0 <= (l - s - t).hi,
            "Plucker data",
        )
        if h in TESTS:
            g = [interval(0)] * 35
            g[a] = g[b] = interval(1)
            g[c] = g[d] = -s / l
            g[e] = g[f] = -t / l
            J.append(g)
    # These are all sixteen ratios attaining the maximum.
    # The exact equality pattern is also checked in chart.py.
    for k, (a, b) in enumerate(ordered):
        u = p[triples.index(a)] / p[triples.index(b)]
        if k in EDGES + OTHER:
            need(u.lo > 302 * SCALE // 100, "binding ratio")
        else:
            need(u.hi < 3 * SCALE, "additional ratio")
    return [[-v for v in change(i)] for i in EDGES] + J


def gradient(C, s, p, V):
    R = [
        [
            sum(t * C[i][a] * C[i][b] for i, t in zip(support, p, strict=True))
            for b in range(4)
        ]
        for a in range(4)
    ]
    g = [interval(0)] * 35
    total = interval(0)
    varying = []
    for B, w in zip(blocks, V, strict=True):
        inverse = inv([C[i] for i in B])
        u = [dot(row, w) for row in transpose(inverse)]
        v = solve(R, w)
        for i, weight in zip(support, p, strict=True):
            h = weight * dot(C[i], v) / s
            for j, b in enumerate(B):
                q = dot(C[i], transpose(inverse)[j])
                value = h * u[j] * q
                total += value
                if i in B:
                    continue
                need(value.lo > 0, "coefficient")
                varying.append(value)
                dest = index((set(B) - {b}) | {i})
                g[dest] += value
                g[index(B)] -= value
    need(
        total.lo <= SCALE <= total.hi
        and min(v.lo for v in varying) > 3 * SCALE // 1000,
        "normalization or coefficient margin",
    )
    return g


def check_slope(C, s, p, V):
    J = jacobian(C)
    g = gradient(C, s, p, V)
    need(len(J) == 34 and len(EDGES) == 12, "dual dimension")
    # All forms kill the constants, so a single coordinate may be removed.
    reduced = [row[1:] for row in J]
    weights = solve(transpose(reduced), g[1:])
    need(min(t.lo for t in weights) > SCALE // 100, "positive combination")
    lam = sum(weights[:12])
    need(interval_units(lam, 10) == (89351955488, 89351955489), "slope")
    dz = [interval(0)] + solve(reduced, [-1] * 12 + [0] * 22)
    for h in (77, 283):
        z = dot(change(h), dz)
        need(-7 * SCALE < z.lo and z.hi < -6 * SCALE, "release direction")
    for a, b, c, d in [(82, 72, 94, 84), (286, 277, 262, 253)]:
        need(
            all(
                (x - y - z + u).lo == (x - y - z + u).hi == 0
                for x, y, z, u in zip(
                    change(a), change(b), change(c), change(d), strict=True
                )
            ),
            "redundant edge",
        )
    return lam


def main():
    C, Z = data()
    x, B = center(C, Z)
    H, s = certify(C, Z, x, B)
    _, _, p, V = unpack([Interval(v - radius, v + radius) for v in x])
    lam = check_slope(C, s, p, V)
    print(
        "12 active ratios, 22 tangent forms, slope in units 10^-10",
        interval_units(lam, 10),
    )


if __name__ == "__main__":
    main()
