"""Read paths.txt backwards, checking the local changes, supports and cuts.
Use Python 3.10+, standard library, with assertions enabled.
"""

import json
from functools import lru_cache
from itertools import combinations, pairwise
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def geometry(layers, square):
    # Homogeneous coordinates normalized at each centroid operation.
    xyz = (
        [(-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1), (0, 0, 1)]
        if square
        else [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]
    )
    pts = [(1, *v) for v in xyz]
    facets = (
        list(combinations(range(4), 3))
        if not square
        else [(0, 1, 4), (0, 3, 4), (1, 2, 4), (2, 3, 4)]
    )
    parents = {}
    guard = {}

    def append(t, k):
        d = 1000**k
        m = lcm(*(pts[i][0] for i in t))
        row = [3 * d * m] + [
            (d + 1) * sum(m // pts[i][0] * pts[i][j] for i in t) for j in (1, 2, 3)
        ]
        h = gcd(*row)
        v = len(pts)
        parents[v] = frozenset(t)
        pts.append(tuple(x // h for x in row))
        return v

    def descend(triangle, stage):
        a, b, c = triangle
        i = 4 * stage + 1
        u = append(triangle, i)
        r = append((u, a, b), i + 1)
        s = append((u, b, c), i + 1)
        t = append((u, c, a), i + 1)
        p = append((a, r, u), i + 2)
        q = append((b, s, u), i + 2)
        w = append((c, t, u), i + 2)
        made = []
        for f in [(r, p, u), (s, q, u), (t, w, u)]:
            v = append(f, i + 3)
            for e in combinations(f, 2):
                made.append(tuple(sorted(e + (v,))))
        assert all(sum(j in f for f in made) >= 2 for j in range(u, u + 10))
        if stage + 1 < layers:
            for face in sorted(made):
                descend(face, stage + 1)
        guard[triangle] = (
            range(u, len(pts)),
            [(a, u, p, t), (b, u, q, r), (c, u, w, s)],
        )

    for t in facets:
        descend(t, 0)
    m = lcm(*(r[0] for r in pts))
    out = [tuple(m // d * x for x in rest) for d, *rest in pts]
    if not square:
        assert len(pts) ** 6 < 2**128
        out = [
            (a * 2**128 + i, b * 2**128 + i * i, c * 2**128 + i**3)
            for i, (a, b, c) in enumerate(out)
        ]
    return out, parents, guard


def check(row):
    x, parent, guard = geometry(row["depth"], row["square"])
    seq = row["sequence"]
    final = [frozenset(v) for v in row["cells"]]
    assert len(final) == len(set(final))
    assert sorted(seq) == sorted(parent)
    assert all(0 <= i < len(x) for t in final for i in t)

    @lru_cache(None)
    def plane(f):
        p, q, r = (x[i] for i in f)
        a, b, c = (v - w for v, w in zip(q, p))
        d, e, g = (v - w for v, w in zip(r, p))
        u, v, w = b * g - c * e, c * d - a * g, a * e - b * d
        return u, v, w, -(u * p[0] + v * p[1] + w * p[2])

    def side(f, i):
        u, v, w, h = plane(f)
        a, b, c = x[i]
        return a * u + b * v + c * w + h

    def volume(t):
        a, b, c, d = tuple(t)
        return abs(side((a, b, c), d))

    ids = set(range(len(x)))
    walk = final[:]
    pending = set()
    history = []
    # Recover every preceding path and every attachment independently.
    for z in reversed(seq):
        at = [i for i, t in enumerate(walk) if z in t]
        assert len(at) == 3 and max(at) - min(at) == 2
        start = min(at)
        block = walk[start : start + 3]
        universe = frozenset.union(*block)
        common = frozenset.intersection(*block)
        assert len(universe) == 5 and len(common) == 2 and z in common
        f = universe - common
        assert f == parent[z] and set(block) == {universe - {i} for i in f}
        old = universe - {z}
        assert sum(volume(t) for t in block) == volume(old) + volume(f | {z})
        assert all(volume(t) for t in (*block, old, f | {z}))
        (y,) = common - {z}
        a, b, c = f
        co = [side((y, z, a), b), side((y, z, b), c), side((y, z, c), a)]
        assert min(co) > 0 or max(co) < 0
        assert side(f, y) * side(f, z) < 0
        walk[start : start + 3] = [old]
        assert len(walk) == len(set(walk)) and all(
            len(g & h) == 3 for g, h in pairwise(walk)
        )
        pending = {t for t in pending if z not in t} | {f}
        earlier = set(walk)
        b = len(earlier - set(final))
        s = sum(
            t not in earlier and (i == 0 or final[i - 1] in earlier)
            for i, t in enumerate(final)
        )
        assert s <= b <= len(pending)
        history.append((len(pending), b, s))
    base = 5 if row["square"] else 4
    targets = {(0, 1, 2, 4), (0, 2, 3, 4)} if row["square"] else {(0, 1, 2, 3)}
    assert {tuple(sorted(t)) for t in walk} == targets
    surf = {}
    for t in walk:
        for i in t:
            f = t - {i}
            if f in surf:
                del surf[f]
            else:
                surf[f] = i
    assert all(len(g & h) == 3 for g, h in pairwise(final))
    assert all(i in set(range(base)) for f in surf for i in f)
    for v in seq:
        # F is the only facet seen. Its three new neighbors keep their
        # opposite witness at the fourth site of the new stacking cell.
        f = parent[v]
        assert f in surf
        for t, witness in surf.items():
            a, b = side(t, witness), side(t, v)
            assert a * b and (a * b < 0) == (t == f)
        del surf[f]
        for i in f:
            surf[f - {i} | {v}] = i
    assert all(len(t) == 3 for t in surf)
    for f, (desc, arms) in guard.items():
        assert all(
            (side(f, i) * side(f, desc[0]) > 0) == (i in desc) for i in ids - set(f)
        )
        for a, u, p, q in arms:
            assert frozenset((a, u, p)) in surf and frozenset((a, u, q)) in surf
            t = (u, p, q)
            assert all(side(t, a) * side(t, i) < 0 for i in ids - {a, u, p, q})
    values = tuple(map(max, zip(*history)))
    assert values == {44: (6, 5, 4), 45: (6, 4, 3), 404: (10, 9, 6)}[len(x)]
    print(
        "Vertices",
        len(x),
        "reversed steps",
        len(seq),
        "max pending, lost, runs",
        values,
        flush=True,
    )


if __name__ == "__main__":
    for data in Path(__file__).with_name("paths.txt").read_text().splitlines():
        check(json.loads(data))
