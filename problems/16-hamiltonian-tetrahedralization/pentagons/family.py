"""Build and certify the pentagonal family. Python 3.10+.

The two indices of a horizontal edge are (level, start); vertical edges
are stored as (2, index). The edge names index the patches. All geometry
in this file is integral or rational.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import runpy

from patch import DISK, FAN, PATCH, PORTS, RIM, check_table, disk_checks, graph

# Reuse the existing equilibrium-stress lift on a sphere with a triangular
# outside face. Use sparse elimination here for the larger examples.
lift = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                          "hard-instance" / "generate.py"))["lift"]


def pattern(k):
    if k < 4 or k % 2:
        raise ValueError("k must be even and at least four")
    ids = {}

    def site(*args):
        return ids.setdefault(args, len(ids))

    def black(t, i):
        return site("prism", t, i % k)

    def cap(t, i):
        return site("path", t, min(i % k, k-i % k))

    def side(t, i):
        return site("square", i % k, t if not i % 2 else -1)

    rims = {}
    for i in range(k):
        for t in range(2):
            rims[t, i] = [side(t, i), black(t, i), cap(t, i),
                          cap(t, i+1), black(t, i+1)]
        even, odd = (i-1, i) if i % 2 else (i, i-1)
        rims[2, i] = [side(0, odd), black(0, i), side(0, even),
                      side(1, even), black(1, i)]

    # The two k-gonal paths and the two end verticals give a Hamiltonian
    # cycle of the prism. Insert each other edge at one of its ends.
    order = [(2, 0)]
    for i in range(k-1):
        if i:
            order.append((2, i))
        order.append((0, i))
    order += [(0, k-1), (2, k-1), (1, k-1)]
    order += [(1, i) for i in range(k-2, -1, -1)]
    assert set(order) == set(rims) and len(order) == 3*k

    def sides(e):
        r = rims[e]
        return [frozenset((a, b)) for a, b in zip(r, r[1:]+r[:1])]

    def port(e, f):
        # At the prism vertex used by the order the two patches share
        # one old spoke. They might share another edge away from it.
        candidates = [i for i, s in enumerate(sides(e)) if i != 2 and
                      s in sides(f) and s != sides(f)[2]]
        (i,) = candidates
        return i

    marks = {}
    for j, e in enumerate(order):
        marks[e] = (port(e, order[j-1]), port(e, order[(j+1) % len(order)]))
        assert marks[e][0] != marks[e][1]
    assert set(marks[2, 1]) == {0, 1}
    maps = {}
    for e, ring in rims.items():
        assert len(set(ring)) == 5
        phi = dict(zip(RIM, ring))
        for u in range(24):
            if u not in phi:
                phi[u] = site("private", e, u)
        maps[e] = phi
    facets = [tuple(sorted(phi[u] for u in triangle))
              for phi in maps.values() for triangle in DISK.values()]
    assert len(ids) == 123*k//2+2
    assert len(facets) == len(set(facets)) == 123*k
    return maps, order, marks, facets


def drawing(facets):
    adj = graph(facets)
    border = facets[0]
    points = dict(zip(border, [(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]))
    # Weighted networks. Eliminating one vertex adds a positive conductance
    # to every pair of its current neighbors. Undo in reverse order.
    g = {i: dict.fromkeys(row, F(1)) for i, row in adj.items()}
    pending = set(adj) - set(border)
    stack = []
    while pending:
        v = min(pending, key=lambda i: (len(g[i]), i))
        pending.remove(v)
        row = g.pop(v)
        total = sum(row.values())
        stack.append((v, row, total))
        for w in row:
            del g[w][v]
        for a, b in combinations(row, 2):
            g[b][a] = g[a][b] = g[a].get(b, 0) + row[a]*row[b]/total
    for v, row, total in reversed(stack):
        points[v] = tuple(sum(w*points[u][j] for u, w in row.items()) / total
                          for j in range(2))
    return points


def plane(a, b, c):
    x, y, z = (i-j for i, j in zip(b, a))
    X, Y, Z = (i-j for i, j in zip(c, a))
    u, v, w = y*Z-z*Y, z*X-x*Z, x*Y-y*X
    return u, v, w, -u*a[0]-v*a[1]-w*a[2]


def orient(P, t):
    a, b, c, d = (P[i] for i in t)
    u, v, w, z = plane(a, b, c)
    return u*d[0]+v*d[1]+w*d[2]+z


def supporting(P, facets):
    for a, b, c in facets:
        u, v, w, d = plane(P[a], P[b], P[c])
        sign = 0
        for j, (x, y, z) in enumerate(P):
            if j == a or j == b or j == c:
                continue
            h = u*x + v*y + w*z + d
            if not h or sign and (h > 0) != (sign > 0):
                return False
            sign = 1 if h > 0 else -1
    return True


def realize(k, facets):
    edges = defaultdict(list)
    for i, t in enumerate(facets):
        for e in combinations(t, 2):
            edges[e].append(i)
    assert all(len(row) == 2 for row in edges.values())
    xyz = lift(facets, edges, drawing(facets))
    # The final acceptance criterion is strict support on the integer
    # coordinates. No conclusions are transferred by perturbation.
    digits = max(16, k*2)
    while True:
        grid = [tuple(round(x*10**digits) for x in p) for p in xyz]
        if supporting(grid, facets):
            return digits, grid
        digits *= 2


def forward(P, a, b):
    face = sorted(a & b)
    assert len(face) == 3
    tips = a ^ b
    new = [tips | {i, j} for i, j in combinations(face, 2)]
    (u, v) = sorted(tips)
    # The segment uv crosses the relative interior of the common
    # triangle iff all three oriented edge volumes have the same sign.
    sides = [orient(P, (u, v, face[i-1], face[i])) for i in range(3)]
    if min(sides) <= 0 <= max(sides):
        return None
    assert orient(P, (*face, u))*orient(P, (*face, v)) < 0
    assert sum(abs(orient(P, t)) for t in new) == sum(abs(orient(P, t)) for t in (a, b))
    return new


def certificate(k, maps, order, marks, P):
    apex = (2, 1)
    p = maps[apex][7]
    cycle, first, second, flips = [], [], [], []

    for e in order:
        u, v = marks[e]
        key = f"{min(u,v)}{max(u,v)}"
        phi = maps[e]

        def cone(t):
            return frozenset([p] + [phi[j] for j in t])

        cells = {i: cone(t) for i, t in DISK.items() if p not in map(phi.get, t)}

        def route(row):
            (seq,) = row["paths"]
            return [cells[i] for i in (seq if u < v else reversed(seq))]

        if e == apex:
            sub = route(PATCH["apex"])
            assert set(sub) == set(cells.values())
            for target in (cycle, first, second):
                target.extend(sub)
            continue

        rows = [z for z in PATCH["modified"] if z["name"] == key]
        first.extend(route(rows[0]))
        second.extend(route(rows[1]))
        for a, b in zip(FAN, FAN[1:]+FAN[:1]):
            change = forward(P, cells[a], cells[b])
            if change is not None:
                break
        else:
            raise AssertionError("no strict spoke")
        row = next(z for z in rows if z["omit"] in (a, b))
        old = cells[b] if row["omit"] == a else cells[a]
        sub = route(row)
        i = sub.index(old)
        enter = sub[i-1] & old if i else cone(PORTS[u])
        leave = sub[i+1] & old if i+1 < len(sub) else cone(PORTS[v])
        (left,) = (t for t in change if enter <= t)
        (right,) = (t for t in change if leave <= t)
        assert left != right
        (mid,) = set(change)-{left, right}
        sub[i:i+1] = [left, mid, right]
        cycle.extend(sub)
        flips.append(sorted([sorted(cells[a]), sorted(cells[b])]))

    def ordered(L):
        assert len(L) == len(set(L)) and all(len(t) == 4 for t in L)
        assert all(len(a & b) == 3 for a, b in zip(L, L[1:]+L[:1]))
        return [sorted(t) for t in L]

    assert len(flips) == 3*k-1 and len(cycle) == 126*k-6
    return {"k": k, "vertices": P, "apex": p, "flips": flips,
            "patches": [[phi[i] for i in range(24)] for phi in maps.values()],
            "cycle": ordered(cycle), "overlap": [ordered(first), ordered(second)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    check_table()
    disk_checks()
    maps, order, marks, facets = pattern(args.k)
    digits, P = realize(args.k, facets)
    data = certificate(args.k, maps, order, marks, P)
    print(f"k={args.k}, order {len(P)}, grid 10^{digits}, {len(data['cycle'])} cells")
    args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    main()
