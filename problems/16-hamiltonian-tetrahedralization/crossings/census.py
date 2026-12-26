"""Independent census of vertex-only tetrahedralizations on the ten points.

A five-vertex circuit excludes cells that would meet improperly.
A branch fills a currently unmatched triangle with a compatible cell.
The two searches for paths and cycles use the resulting abstract dual.
"""

from collections import Counter
from functools import cache
from itertools import combinations as C
from math import lcm

Q = [
    (-1, 130, 411),
    (0, 124, 383),
    (147, 0, 513),
    (0, 147, 513),
    (-56, -9, 206),
    (21, 27, 1),
    (55, 21, 129),
    (-118, -88, 513),
    (-73, -37, 246),
]
a = lcm(*(t[2] for t in Q))
P = [tuple(c * (a // z) for c in (x, y, 1)) for x, y, z in Q] + [(0, 0, 0)]
V = range(10)


def d(t):
    i, j, k, l = t
    u, v, w = [[y - x for x, y in zip(P[i], P[q])] for q in (j, k, l)]
    return sum(
        u[j] * (v[(j + 1) % 3] * w[(j + 2) % 3] - v[(j + 2) % 3] * w[(j + 1) % 3])
        for j in range(3)
    )


T = list(C(V, 4))
vol = [abs(d(t)) for t in T]
assert all(vol)
bdry = set()
for f in C(V, 3):
    if len({d((*f, q)) > 0 for q in V if q not in f}) == 1:
        bdry.add(f)
print("support", sorted(bdry))
volume = sum(abs(d((*f, 9))) for f in bdry if 9 not in f)


def bit(t):
    return sum(1 << i for i in t)


def each(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m -= u


S = {
    f: bit(i for i, t in enumerate(T) if set(f) <= set(t))
    for r in (2, 3, 4)
    for f in C(V, r)
}
Z = (1 << len(T)) - 1
good = [Z ^ (1 << i) for i in range(len(T))]
# A circuit forbids every pair containing its two opposite shores.
for h in C(V, 5):
    e = tuple(v for k, v in enumerate(h) if (-1) ** k * d(h[:k] + h[k + 1 :]) > 0)
    f = tuple(v for v in h if v not in e)
    assert len(e) in (2, 3)
    for i in each(S[e]):
        good[i] &= ~S[f]
    for i in each(S[f]):
        good[i] &= ~S[e]
edges = {f: S[f] for f in C(V, 3)}
B = list(edges)
tog = [bit(B.index(f) for f in C(t, 3)) for t in T]


def walk(pool, missing, total, h):
    # When a previously exposed triangle reappears, compatibility
    # forces the new cell to lie on the other side. Boundary faces
    # start exposed. No completed face can be covered again.
    if not missing:
        assert total == 0
        yield h
        return
    ok = None
    m = 100
    for k in each(missing):
        r = pool & edges[B[k]]
        n = r.bit_count()
        if n == 0:
            return
        if n < m:
            ok = r
            m = n
    for i in each(ok):
        assert total >= vol[i]
        yield from walk(pool & good[i], missing ^ tog[i], total - vol[i], h + (i,))


def fill():
    return walk(Z, bit(B.index(f) for f in bdry), volume, ())


def mates(CELLS, R):
    K = len(CELLS)
    ot = [next(i for i, t in enumerate(CELLS) if (1 << t) & edges[f]) for f in R]
    ns = [
        bit(j for j, b in enumerate(CELLS) if len(set(T[a]) & set(T[b])) == 3)
        for a in CELLS
    ]
    exits = [bit(j for j, u in enumerate(ot) if u == i) for i in range(K)]
    out = set()

    def rec(cells, ends, label, z, M):
        if not cells:
            return
        cells ^= 1 << z
        for j in each(exits[z] & ends):
            m = (*M, (label, j))
            rest = ends ^ (1 << j)
            if rest:
                v = next(each(rest))
                if cells >> ot[v] & 1:
                    rec(cells, rest ^ (1 << v), v, ot[v], m)
            elif not cells:
                out.add(m)
        if not exits[z] & ends:
            for w in each(cells & ns[z]):
                rec(cells, ends, label, w, M)

    rec((1 << K) - 1, (1 << len(R)) - 2, 0, ot[0], ())
    return out


def cycle(M):
    H = [set(T[t]) for t in M]
    k = len(H)
    ns = [bit(j for j, b in enumerate(H) if len(b & a) == 3) for a in H]
    p = min(range(k), key=lambda i: ns[i].bit_count())
    if ns[p].bit_count() < 2:
        return

    @cache
    def ext(i, T):
        if T == 0:
            return (i,) if ns[i] >> p & 1 else None
        if (T & ns[p]) == 0:
            return
        for j in each(ns[i] & T):
            x = ext(j, T ^ (1 << j))
            if x:
                return (i,) + x

    result = ext(p, ((1 << k) - 1) ^ (1 << p))
    ext.cache_clear()
    return result


rim = [0, 3, 8, 7, 6, 2]
ports = [tuple(sorted((x, y, 9))) for x, y in zip(rim, rim[1:] + rim[:1])]
ears = {T.index(t) for t in [(0, 2, 3, 9), (3, 7, 8, 9), (2, 6, 7, 9)]}
tot = Counter()
ch = Counter()
ma = Counter()
sample = {}
for m in fill():
    left = [i for i, p in enumerate(ports) if any(1 << t & edges[p] for t in m)]
    r = len(left)
    tot[r] += 1
    if r == 6:
        assert ears <= set(m)
        h = tuple(t for t in m if t not in ears)
        mh = mates(h, ports)
        ma.update(mh)
        if mh:
            assert all(9 in T[t] for t in h)
    if r >= 4:
        x = cycle(m)
        if x:
            ch[r] += 1
            sample.setdefault(r, (left, ["".join(map(str, T[m[i]])) for i in x]))
print("full", tot, "local", ma, "cycles at r>=4", ch, "sample", sample)
assert tot == {0: 1440, 1: 1213, 2: 3710, 3: 3660, 4: 2161, 5: 560, 6: 63}
assert ma == {
    ((0, 1), (2, 5), (3, 4)): 1,
    ((0, 3), (1, 2), (4, 5)): 1,
    ((0, 5), (1, 4), (2, 3)): 1,
}
assert ch == {4: 1631, 5: 145}
