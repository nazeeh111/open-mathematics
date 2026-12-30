"""Independent tree-flow oracle for the two signs of one exceptional color."""

from collections import Counter
from itertools import groupby, pairwise
from math import gcd
from random import Random

from track_arrays import full

from track_stretch import Stretched


def primitive(t):
    k, S, H = t.k, t.S, t.H
    a = full(k, S, H, t.op)
    if t.lo is None:
        z = t.M if t.op else S
        E = {n * z % H: n * z // H - (t.M if t.op else 0) for n in range(H)}
        c = 0
        e = k - 1 if t.op else 0
    else:
        _, _, levels, _, c, old = primitive(t.lo)
        E = {i: t.sign * v for i, v in levels.items()}
        e = old if t.op else k - 1 - old
    w = next(w for u, x, w in a[c] if u == e and x == 0)
    L = {}
    for b, label in enumerate(a):
        for u, _, y in label:
            assert L.setdefault(y, E[b] + u) == E[b] + u
    assert t.E == E[c] and t.Z == L[w] and t.end == e
    return a, E, L, c, w, e


def expand(t):
    a, E, L, root, tip, _ = primitive(t)
    s, h, H, S = t.s, t.h, t.H, t.S
    deg = [set() for _ in range(H + S)]
    C = [[] for _ in range(S)]
    X = [[] for _ in range(H)]
    for c, label in enumerate(a):
        for w, seg in groupby(label, lambda p: p[2]):
            u, x, _ = next(seg)
            X[c].append((w, u))
            C[w].append((x, c))
            deg[c].add(w + H)
            deg[w + H].add(c)
    demand = [s - (t.delta - t.adj) * (c == root) for c in range(H)]
    need = [h + t.adj * (w == tip) for w in range(S)]
    D = demand + need
    assert sum(demand) == sum(need)
    edge = {}
    Q = [u for u in range(H + S) if len(deg[u]) == 1]
    for u in Q:
        if not deg[u]:
            assert D[u] == 0
            continue
        v = deg[u].pop()
        deg[v].remove(u)
        edge[min(u, v), max(u, v) - H] = D[u]
        assert D[u] > 0
        D[v] -= D[u]
        D[u] = 0
        if len(deg[v]) == 1:
            Q.append(v)
    assert not any(D)
    begin = {}
    for w, row in enumerate(C):
        x = 0
        for _, c in sorted(row):
            begin[c, w] = x
            x += edge[c, w]
        assert x == need[w]
    labels = [[] for _ in range(H)]
    colors = [[] for _ in range(S)]
    for c, entries in enumerate(X):
        for w, u in entries:
            for x in range(begin[c, w], begin[c, w] + edge[c, w]):
                colors[w].append((x, u, len(labels[c]), c))
                labels[c].append((u, x, w))
        assert len(labels[c]) == demand[c]
        for (v, x, w), (u, y, z) in pairwise(labels[c]):
            assert u > v or (u == v and y >= x + 1 + (w != z))
    for w, row in enumerate(colors):
        row.sort()
        assert len(row) == need[w]
        assert all(i == x for i, (x, *_) in enumerate(row))
        for (_, u, j, c), (_, v, y, b) in pairwise(row):
            assert (v > u if t.op else v < u) or (v == u and y >= j + 1 + (b != c))
    return labels, colors, E, L


def check(t, rng, count, exhaustive):
    labels, colors, E, L = expand(t)
    es = set(E.values())
    zs = set(L.values())
    assert all(t.labn(e) == list(E.values()).count(e) for e in es)
    assert all(t.count(z) == list(L.values()).count(z) for z in zs)
    print(
        "step", t.op, t.S, t.H, t.s, t.h, t.delta, t.adj, t.E, t.Z, t.end, flush=True
    ) if exhaustive else None
    for z in sorted(zs):
        if exhaustive:
            cases = (
                (x, k, j)
                for x in range(t.h + max(0, t.adj) + 1)
                for k in range(-1, t.k + 1)
                for j in range(-1, t.s + abs(t.delta) + 2)
            )
        else:
            cases = (
                (
                    rng.randrange(t.h + max(0, t.adj) + 1),
                    rng.randrange(t.k),
                    rng.randrange(-1, t.s + 2),
                )
                for _ in range(24)
            )
        rows = [row for i, row in enumerate(colors) if L[i] == z]
        for x, k, j in cases:
            avail = [row[x] for row in rows if x < len(row)]
            actual = sum(
                (u if t.op else t.k - 1 - u, b) <= (k, j) for _, u, b, _ in avail
            )
            calc = t.F(z, x, k, j)
            assert actual == calc, (
                "F",
                t.op,
                t.S,
                t.H,
                t.s,
                t.h,
                t.delta,
                z,
                x,
                k,
                j,
                actual,
                calc,
                avail,
            )
            count["F"] += 1
    for e in sorted(es):
        if exhaustive:
            cases = (
                (j, v, x)
                for v in range(-1, t.k + 1)
                for x in range(-1, t.h + max(0, t.adj) + 1)
                for j in range(-1, t.s + abs(t.delta) + 2)
            )
        else:
            cases = (
                (
                    rng.randrange(-1, t.s + 2),
                    rng.randrange(t.k),
                    rng.randrange(-1, t.h + max(0, t.adj) + 1),
                )
                for _ in range(24)
            )
        rows = [row for i, row in enumerate(labels) if E[i] == e]
        for j, v, x in cases:
            actual = sum(j < 0 or j < len(row) and row[j][:2] <= (v, x) for row in rows)
            calc = t.J(e, j, v, x)
            assert actual == calc, (
                "J",
                t.op,
                t.S,
                t.H,
                t.s,
                t.h,
                t.delta,
                e,
                j,
                v,
                x,
                actual,
                calc,
                rows,
            )
            count["J"] += 1
    count["arrays"] += 1
    return labels, colors, E, L


def run(k, d, g, s, h, thorough=True):
    rng = Random(523)
    t = Stretched(k, d, g, s, h)
    stats = Counter()
    chain = [t]
    while chain[-1].lo:
        chain.append(chain[-1].lo)
    for y in reversed(chain):
        check(y, rng, stats, thorough)
    return stats


def sampled():
    stats = Counter()
    rng = Random(9551)
    for k in range(3, 7):
        for d in range(2, 24):
            for g in range(1, d):
                if gcd(d, g) > 1 or d * d + g * g - k * d * g > 1:
                    continue
                for sign in (1, -1):
                    c = sign * pow(g, -1, d) % d
                    e = (c * g - sign) // d
                    m = rng.choice([1, 2])
                    inc = rng.choice([1, 2, 5])
                    s = m * d + inc * c
                    h = m * g + inc * e
                    try:
                        stats += run(k, d, g, s, h, False)
                    except Exception:
                        print("failed", k, d, g, s, h, flush=True)
                        raise
                    stats["cases"] += 1
                    stats["positive" if sign > 0 else "negative"] += 1
        print(k, dict(stats), flush=True)
    return stats


if __name__ == "__main__":
    for row in [
        (3, 5, 2, 8, 3),
        (3, 7, 4, 12, 7),
        (3, 8, 3, 13, 5),
        (3, 13, 5, 21, 8),
        (3, 17, 7, 22, 9),
    ]:
        print(row, run(*row))
    print(sampled())
