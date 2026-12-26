"""Use all trit columns on each remaining span.

The table only assigns names and coordinate bases. The main function
checks that it covers all cases left by the enumerations. Case numbers
are stable across compilers and do not depend on a sort order.
"""

import sys
from fractions import Fraction as Fr
from math import gcd
from itertools import combinations, product
from collections import Counter
from pathlib import Path
from planes import mat, dot, cross, code, full, partition, pair, D

TABLE = [
    [11, [-5, -5, -5, -5, 0, 0, -9, -7, -5, 0, 0, -5], [343, 57706, 57804]],
    [13, [-6, -4, -5, -5, -1, -2, -7, -1, -1, 6, -5, -5], [18921, 35490, 49076]],
    [14, [-7, -6, -2, -1, 5, 0, -7, -1, 2, 6, 5, 0], [2773, 23279, 45899]],
    [15, [-7, -6, -2, -1, 5, 0, -7, -6, 0, -5, -6, -2], [31513, 42208, 45868]],
    [16, [-7, -6, -5, -5, 1, -1, -7, -6, 4, 6, -5, 0], [18508, 35959, 48392]],
    [17, [-6, -5, -5, -6, -1, -5, -6, -5, -2, 4, -5, -5], [532, 36924, 58684]],
    [18, [-7, -7, -4, -1, 0, 0, -7, -7, -2, -3, 0, -7], [2422, 4830, 50594]],
    [19, [-7, -7, -4, -1, 0, 0, -7, -7, -1, -3, 0, -7], [2415, 7231, 50573]],
    [20, [-7, -4, -2, 0, -1, -3, -8, -3, -5, -1, -7, -7], [21223, 35168, 52363]],
    [21, [-6, -6, -3, -5, 2, 5, -8, -5, 3, -2, -5, 0], [3990, 6140, 51989]],
    [28, [-7, -4, -6, -2, 1, 1, -7, -4, 4, -3, -3, 3], [20560, 40821, 58886]],
    [31, [-8, -8, -3, 1, 0, -1, -9, -9, -1, -1, 3, 1], [2405, 6687, 50568]],
    [34, [-9, -6, -1, -2, 0, -4, -9, -3, -1, -2, -2, 3], [19535, 25028, 38709]],
    [72, [-7, -7, -5, -3, 4, 2, -7, -7, 3, -2, -5, -2], [7061, 51030, 57782]],
    [73, [-6, -3, -5, -2, -2, -5, -8, -8, 2, -3, -5, -3], [8390, 16811, 55737]],
    [75, [-7, -4, -7, -4, 1, 1, -7, -3, 4, -2, -3, 3], [4478, 17116, 59920]],
    [76, [-7, -4, -4, -4, -3, -4, -10, -3, 4, 1, 0, 3], [7857, 31263, 34325]],
    [80, [-6, -4, -1, -2, 0, 5, -9, -8, -3, 1, 5, 0], [21875, 33226, 41118]],
    [81, [-5, -5, -3, 1, 1, -3, -9, -6, -5, -5, -4, -6], [4709, 6474, 55396]],
    [82, [-5, -3, -4, -1, -1, -3, -10, -7, -6, 0, 1, -3], [17794, 25530, 37781]],
    [83, [-7, -4, -3, 1, 1, -2, -9, -5, -6, 0, -1, -4], [17794, 25530, 37781]],
]
REFLECT = {11, 13, 14, 15, 16, 18, 19, 34, 72}
BINARY = {17, 21, 28, 31, 73, 75, 76}
RATIONAL = {80, 81, 82, 83}


def named():
    info = {}
    for i, t, B in TABLE:
        k = (tuple(t), full(list(map(code, B))))
        assert k not in info
        info[k] = (i, B)
    assert len(info) == len(TABLE)
    return info


def independent(v):
    return any(dot(a, cross(b, c)) for a, b, c in combinations(v, 3))


def coordinates(B, U):
    rows = list(zip(*B))
    ix = next(
        q for q in combinations(range(12), 3) if dot(rows[q[0]], cross(rows[q[1]], rows[q[2]]))
    )
    a, b, c = [rows[i] for i in ix]
    d = dot(a, cross(b, c))
    dual = tuple(zip(cross(b, c), cross(c, a), cross(a, b)))

    def get(u):
        v = [u[i] for i in ix]
        q = tuple(dot(r, v) for r in dual)
        assert all(dot(r, q) == x * d for r, x in zip(rows, u))
        return q

    return list(map(get, U)), d


def primitive(v):
    z = gcd(*v) or 1
    return tuple(x // z for x in v)


def data(t, F, base=None):
    X = list(map(code, F))
    if base is None:
        base = next(B for B in combinations(F, 3) if independent(list(zip(*(code(k) for k in B)))))
    B = list(map(code, base))
    pivots = [F.index(x) for x in base]
    vec, d = coordinates(B, X + [t])
    # When a case is named the chosen basis will give integral coordinates.
    g = gcd(d, *(a for row in vec for a in row))
    g = g if d > 0 else -g
    Q = [tuple(x // g for x in row) for row in vec]
    w = Q.pop()
    M = list(zip(*(mat(a, b) for a in B for b in B)))
    weights = [mat(x, x) for x in X]
    assert all(v[0] > 0 for v in weights)
    return dict(
        axis=t,
        labels=F,
        base=base,
        pivots=pivots,
        words=X,
        Q=Q,
        denom=d // g,
        W=w,
        coeff=M,
        weights=weights,
    )


def outer(a, b):
    return tuple(x * y for x in a for y in b)


def transpose(a):
    return tuple(a[i + 3 * j] for i in range(3) for j in range(3))


def times(A, v):
    return tuple(dot(A[j : j + 3], v) for j in (0, 3, 6))


def reflection(t):
    # Compute the radical of the skew space and one non-rational
    # symmetric form. Every identity below is over Q, including RW=W.
    M = t["coeff"]
    skew = [tuple(x - y for x, y in zip(m, transpose(m))) for m in M]
    c = primitive(next((m[5], m[6], m[1]) for m in skew if any(m)))
    assert all(not any(times(m, c)) for m in skew)
    symmetric = [tuple(x + y for x, y in zip(m, transpose(m))) for m in M[1:]]
    B = next(m for m in symmetric if any(times(m, c)))
    l = times(B, c)
    assert dot(l, c) == 0
    k = next(i for i in range(3) if l[i])
    h = tuple(Fr(B[3 * k + j], l[k]) - Fr(B[4 * k] * l[j], 2 * l[k] ** 2) for j in range(3))
    assert dot(h, c) == 1 and tuple(x + y for x, y in zip(outer(h, l), outer(l, h))) == B
    assert all(a.denominator in (1, 2, 4) for a in h)
    assert dot(h, t["W"]) == 0

    def R(u):
        v = dot(u, h)
        return tuple(x - 2 * v * y for x, y in zip(u, c))

    Q = t["Q"]
    d = {tuple(s * x for x in v): s * (i + 1) for i, v in enumerate(Q) for s in (-1, 1)}
    assert len(d) == 2 * len(Q)
    return tuple(d.get(R(v), 0) for v in Q)


def signs(t, n, rho):
    # For each signed count of the extra labels the three others are
    # determined. Positive and negative occurrences can differ by r_i.
    piv = t["pivots"]
    extra = [j for j in range(len(n)) if j not in piv]
    Q = t["Q"]
    d = t["denom"]
    r = [0] * len(n)
    for free in product(*(range(-n[j], n[j] + 1, 2) for j in extra)):
        x, y, z = t["W"]
        for j, u in zip(extra, free):
            r[j] = u
            a, b, c = Q[j]
            x -= a * u
            y -= b * u
            z -= c * u
        for j, v in zip(piv, (x, y, z)):
            if v % d or abs(v) > n[j] * d or (v // d - n[j]) % 2:
                break
            r[j] = v // d
        else:
            if rho and any(
                q and r[j] != (1 if q > 0 else -1) * r[abs(q) - 1] for j, q in enumerate(rho)
            ):
                continue
            yield tuple(r)


def reflected(n, rho):
    # The origin is fixed. It can also be the zero label.
    odd = (37 - sum(n)) % 2
    for i, a in enumerate(n):
        if a:
            j = rho[i]
            if not j or n[abs(j) - 1] != a or (j == -i - 1 and a % 2):
                return False
            if j == i + 1:
                odd += a % 2
    return odd == 1


def profiles(t, rho=None):
    # Enumerate nonzero-label counts. Store the omitted zero multiplicity
    # as the remaining capacity. Bound the residual energy at every node.
    wt = t["weights"]
    k = len(wt)
    n = [0] * k
    order = sorted(range(k), key=lambda i: wt[i][0])
    top = wt[order[-1]][0]

    def visit(i, left, e):
        if e < 0 or e > top * left:
            return
        if i == k:
            if e:
                return
            if any(dot(n, v) for v in list(zip(*wt))[1:]):
                return
            if rho and not reflected(n, rho):
                return
            if independent([v for m, v in zip(n, t["Q"]) if m]):
                yield tuple(n)
            return
        j = order[i]
        f = wt[j][0]
        lo = e // f if i == k - 1 else 0
        hi = min(e // f, left) if not rho or rho[j] else 0
        for q in range(lo, hi + 1):
            if e - f * q > top * (left - q):
                break
            n[j] = q
            yield from visit(i + 1, left - q, e - f * q)

    yield from visit(0, 37, 167)


def signum(k):
    return (k > 0) - (k > 3) * 2


def row_targets(t):
    def triples(x):
        s = sum(x) % 3
        assert s
        if s == 2:
            s = -1
        for a, b in product(range(-21, 22, 2), repeat=2):
            v = (a, b, s - a - b)
            if all((e - r - u) % 3 == 0 for e, (r, u) in zip(v, pair(x))):
                yield v

    return [x + y for x in triples(t[:6]) for y in triples(t[6:]) if dot(x, x) + dot(y, y) == 446]


def rational_counts(t):
    # A nonzero ninth-root slot fixes a mixed triple. A zero slot leaves
    # an independent choice of the two constant triples at this stage.
    targets = row_targets(t["axis"])
    S = [tuple(signum(D[p]) for p in z) for z in zip(*(pair(u) for u in t["words"]))]
    accepted = []
    pre = 0
    for n in profiles(t):
        empty = [37 - dot(n, tuple(map(abs, row))) for row in S]
        for r in signs(t, n, None):
            pre += 1
            totals = [dot(r, row) for row in S]
            if any(
                all(
                    abs(e - u) <= 3 * m and (e - u + 3 * m) % 6 == 0
                    for e, u, m in zip(x, totals, empty)
                )
                for x in targets
            ):
                accepted.append(n)
    return pre, accepted


def catalogue(P):
    lookup = named()
    keep = {}
    for t, case, F in P:
        key = t, F
        ix, B = lookup.get(key, (None, None))
        v = data(t, F, B)
        if ix is None:
            assert case != "rational"
            assert not any(next(signs(v, n, None), None) for n in profiles(v))
            continue
        assert ix not in keep and v["denom"] == 1
        assert (ix in RATIONAL) == (case == "rational")
        v["ix"] = ix
        v["masks"] = [sum((a % 2) << j for j, a in enumerate(q)) for q in v["Q"]]
        if ix in RATIONAL:
            pre, counts = rational_counts(v)
            z = Counter(37 - sum(n) for n in counts)
            assert (pre, z) == ((163, {1: 25, 2: 10}) if ix < 82 else (477, {2: 267}))
            v["multiplicities"] = sorted(set(counts))
        else:
            rho = reflection(v) if ix in REFLECT else None
            v["rho"] = rho
            v["multiplicities"] = sorted(
                n for n in profiles(v, rho) if next(signs(v, n, rho), None) is not None
            )
        keep[ix] = v
    count = {i: len(t["multiplicities"]) for i, t in sorted(keep.items())}
    print("signed multiplicities", count)
    assert count == {
        11: 529,
        13: 0,
        14: 7,
        15: 7,
        16: 0,
        17: 8,
        18: 2,
        19: 2,
        20: 8,
        21: 43,
        28: 17,
        31: 12,
        34: 0,
        72: 0,
        73: 6,
        75: 12,
        76: 2,
        80: 30,
        81: 30,
        82: 101,
        83: 101,
    }
    return keep


if __name__ == "__main__":
    catalogue(partition(Path(sys.argv[1])))
