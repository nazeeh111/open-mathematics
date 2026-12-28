"""Produce the nonagonal example. No mesh reader is imported here."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json

from route import State, construct, next_state, rotate

M, L = 9, 48
CAP = [(0, 1, 2), (2, 4, 0), (2, 3, 4), (4, 5, 0),
       (5, 7, 0), (5, 6, 7), (7, 8, 0)]
# The first nine rays. The other nine are their negatives.
HALF = [(1000, 0), (940, 342), (766, 643), (500, 866), (174, 985),
        (-174, 985), (-500, 866), (-766, 643), (-940, 342)]


def site(j, i):
    return M*j + i % M


def positions():
    rays = HALF + [(-x, -y) for x, y in HALF]
    return [(4**j * x, 4**j * y, 16**j)
            for j in range(L+1) for i in range(M)
            for x, y in [rays[(2*i+j) % 18]]]


def triangles():
    t = list(CAP)
    for j in range(L):
        for i in range(M):
            v, w = site(j, i), site(j, i+1)
            a, b = site(j+1, i), site(j+1, i+1)
            t.extend([(a, v, w), (a, b, w)])
    t.extend(tuple(site(L, i) for i in z) for z in CAP)
    return t


def link_cycle(t):
    """Track omitted sides, then follow all the other links."""
    start = State.read(M, [(0, 7), (2, 3), (5, 6)])
    cap = State.read(M, [(0, 1), (2, 7), (5, 6)])
    target = State(M, cap.x, rotate(cap.p, 1))
    rows = construct(start, target, L, try_short=True)
    omitted = set()

    def omit(a, b):
        e = tuple(sorted([a, b]))
        assert e not in omitted
        omitted.add(e)

    # Bottom and top caps use two different internal matchings.
    for j, cut in [(0, [(2, 4), (5, 7)]), (L, [(0, 2), (5, 7)])]:
        for a, b in cut:
            omit(site(j, a), site(j, b))
    s = start
    for j in range(L+1):
        for i in sorted(set(range(M)) - set(s.x)):
            omit(site(j, i), site(j, i+1))
        if j < L:
            for i, bit in zip(s.x, rows[j]):
                omit(site(j+1, i), site(j, i+bit))
            s = next_state(s, rows[j])
    assert s.pairs() == target.pairs()
    owners, adj = defaultdict(list), defaultdict(list)
    for i, f in enumerate(t):
        for e in combinations(sorted(f), 2):
            owners[e].append(i)
    for e, (u, v) in owners.items():
        if e not in omitted:
            adj[u].append(v)
            adj[v].append(u)
    assert len(adj) == len(t) and all(len(q) == 2 for q in adj.values())
    f = len(CAP)  # W_0 in the first layer
    walk, v = [f], min(adj[f])
    while v != f:
        assert len(walk) < len(t)
        walk.append(v)
        v, = set(adj[v]) - {walk[-2]}
    assert len(walk) == len(t)
    return walk, rows


def stack(points, face, tip):
    r = 2**28
    v = tuple((r*sum(Fraction(points[a][j]) for a in face)-3*points[tip][j]) /
              (3*(r-1)) for j in range(3))
    points.append(v)
    return len(points)-1


def make():
    points, t = positions(), triangles()
    walk, rows = link_cycle(t)
    f = t[walk[0]]
    first, last = t[walk[1]], t[walk[-1]]
    ends = [tuple(sorted(set(f) & set(q))) for q in (first, last)]
    assert len(set(ends)) == 2
    p = stack(points, f, 2)
    path = [sorted((p, *t[i])) for i in walk[1:]]
    tips = []
    for side in ends:
        v, = set(f) - set(side)
        site_id = stack(points, (*side, p), v)
        tips.append(sorted((*side, p, site_id)))
    path = [tips[0], *path, tips[1]]
    scale = lcm(*(y.denominator for row in points for y in row))
    xyz = [[int(u*scale) for u in row] for row in points]
    return dict(width=M, layers=L, points=xyz, section=sorted(f),
                contacts=[list(e) for e in ends], order=path,
                cuts=[''.join(map(str, row)) for row in rows])


if __name__ == "__main__":
    data = make()
    print("sites, cells, marked sides", len(data["points"]),
          len(data["order"]), data["contacts"])
    path = Path(__file__).with_name("example.json")
    raw = json.dumps(data, separators=(",", ":")) + "\n"
    if path.exists():
        assert path.read_bytes() == raw.encode()
        print("matches", path.name)
    else:
        path.write_bytes(raw.encode())
