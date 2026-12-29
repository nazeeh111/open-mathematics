"""Check pure placing orders with collapsible and two-connected duals.

Python 3.10+, standard library, assertions enabled. Built-in exact fixtures.
Optional additional arguments are JSON objects with a 'vertices' array.
"""

import json
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def tetra_faces(cell):
    return tuple(tuple(sorted(set(cell) - {x})) for x in cell)


def dual(mesh):
    incidence = defaultdict(list)
    for i, t in enumerate(mesh):
        for f in tetra_faces(t):
            incidence[f].append(i)
    adj = [set() for t in mesh]
    for row in incidence.values():
        assert 1 <= len(row) <= 2
        if len(row) == 2:
            a, b = row
            adj[a].add(b)
            adj[b].add(a)
    return adj


def two_connected(adj):
    """Tarjan low-link cut tests for all vertices."""
    n = len(adj)
    assert n >= 3
    found = {}

    def visit(a, p):
        found[a] = len(found)
        low = found[a]
        kids = 0
        for x in adj[a]:
            if x == p:
                continue
            if x in found:
                low = min(low, found[x])
            else:
                kids += 1
                new = visit(x, a)
                if p != -1:
                    assert new < found[a]
                low = min(low, new)
        if p == -1:
            assert kids == 1
        return low

    visit(0, -1)
    assert len(found) == n


def triangle_certificate(adj):
    """Check collapsibility by contracting triangles and double edges."""
    hood = {i: Counter(row) for i, row in enumerate(adj)}
    moves = [0, 0]
    while len(hood) > 1:
        part = None
        for u, row in hood.items():
            for v, k in row.items():
                if k >= 2:
                    part = {u, v}
                    break
                common = set(row) & set(hood[v])
                if common:
                    part = {u, v, min(common)}
                    break
            if part:
                break
        if not part:
            return None
        moves[len(part) - 2] += 1
        pivot = min(part)
        outside = Counter()
        for u in part:
            for v, w in hood[u].items():
                if v not in part:
                    outside[v] += w
                    del hood[v][u]
            del hood[u]
        hood[pivot] = outside
        for v, w in outside.items():
            hood[v][pivot] = w
    return moves


def run(x, kind, compact=False):
    n = len(x)

    @lru_cache(None)
    def side(face):
        a, b, c = (x[i] for i in face)
        u, v, w = (i - j for i, j in zip(b, a))
        r, s, t = (i - j for i, j in zip(c, a))
        l = v * t - w * s
        m = w * r - u * t
        k = u * s - v * r
        h = l * a[0] + m * a[1] + k * a[2]
        d = [l * i + m * j + k * z - h for i, j, z in x]
        assert d.count(0) == 3
        pos = sum(1 << j for j, y in enumerate(d) if y > 0)
        neg = ((1 << n) - 1) ^ pos ^ sum(1 << i for i in face)
        return pos, neg

    allpoints = (1 << n) - 1
    hull = {f for f in combinations(range(n), 3) if 0 in side(f)}
    assert len(hull) == 2 * n - 4 and set().union(*hull) == set(range(n))
    remaining = allpoints
    caps = []

    def patch_for(z, vs):
        rest = remaining ^ (1 << z)
        return [
            f
            for f in combinations(sorted(vs), 3)
            if not rest & (side(f)[0] if side(f)[0] >> z & 1 else side(f)[1])
        ]

    def cut_vertex(v):
        nonlocal hull, remaining
        vs = set().union(*(f for f in hull if v in f)) - {v}
        patch = patch_for(v, vs)
        assert len(patch) == len(vs) - 2
        caps.append((v, patch))
        hull = {f for f in hull if v not in f} | set(patch)
        remaining ^= 1 << v
        assert len(hull) == 2 * remaining.bit_count() - 4

    batches = []
    while remaining.bit_count() > 4:
        nbr = defaultdict(set)
        for f in hull:
            for v in f:
                nbr[v].update(set(f) - {v})
        size = remaining.bit_count()
        if not compact and size == 6 and max(map(len, nbr.values())) == 4:
            break
        bound = 4 if compact or size == 5 else 5
        v = min(
            (a for a in nbr if len(nbr[a]) >= bound), key=lambda a: (len(nbr[a]), a)
        )
        if compact:
            assert len(nbr[v]) <= 10
        if compact or len(nbr[v]) <= 10:
            cut_vertex(v)
            continue
        high = {a for a in nbr if len(nbr[a]) >= 11}
        small = {a for a in nbr if len(nbr[a]) == 4}
        h = len(high)
        m = sum(len(nbr[a] & high) for a in high) // 2
        bad = Counter()
        charged = {a: set() for a in high}
        for y in small:
            u, w = patch_for(y, nbr[y])
            diag = set(u) & set(w)
            assert len(diag) == 2
            if diag <= high:
                bad[tuple(sorted(diag))] += 1
            for a in (nbr[y] - diag) & high:
                charged[a].add(y)
        assert all(b <= 2 for b in bad.values())
        assert len(bad) + m <= (3 * h - 6 if h >= 3 else h - 1)
        # Check the incidence and charge inequalities, including the
        # degree-11 case where the positive part matters.
        low = {v for v in nbr if len(nbr[v]) == 3}
        assert len(low) + h + len(small) == size
        k, t = len(small), len(low)
        types = Counter(len(nbr[v] & small) for v in low)
        u = sum(len(nbr[v] & low) for v in small)
        assert u == sum(i * types[i] for i in range(4))
        S = sum(len(nbr[v]) for v in high)
        e = sum(len(nbr[v] & small) for v in high)
        C = sum(map(len, charged.values()))
        D = sum(bad.values())
        assert S == 6 * h + 2 * k + 3 * t - 12
        assert e == 6 * h + 2 * k - 12 - 2 * m + u
        assert C >= e - k - D
        f3 = sum(set(f) <= high for f in hull)
        f2 = sum(len(set(f) & high) == 2 and len(set(f) & small) == 1 for f in hull)
        B = 3 * f3 + f2
        assert B + 3 * types[0] + types[1] == 2 * m
        assert S - 2 * C <= 12 - 6 * h + 6 * m + 2 * D - B
        eleven = [v for v in high if len(nbr[v]) == 11]
        assert sum(not (nbr[v] & small) for v in eleven) <= 3 * f3
        assert (
            sum(bool(nbr[v] & high) and bool(nbr[v] & small) for v in eleven)
            <= f2 + types[1]
        )
        assert 6 * sum(not (nbr[v] & high) for v in eleven) <= 4 * k
        assert len(eleven) <= B + u + k
        if h >= 3:
            assert C >= k + u and S - 2 * C <= 12 * h - 24 - B
        else:
            assert S - 2 * C <= 6
        assert sum(max(0, len(nbr[v]) - 12) for v in high) < 3 * C
        z = max(
            sorted(high),
            key=lambda v: (3 * len(charged[v]) - max(0, len(nbr[v]) - 12), len(nbr[v])),
        )
        d = len(nbr[z])
        assert 3 * len(charged[z]) > max(0, d - 12)
        # In the cyclic link of z, adjacent degree-four neighbors
        # are consecutive. Take alternating sites on each run.
        left = charged[z].copy()
        assert all(len(nbr[a] & left) <= 2 for a in left)
        independent = set()
        while left:
            y = min(left, key=lambda a: (len(left & nbr[a]), a))
            independent.add(y)
            left -= nbr[y] | {y}
        assert 2 * len(independent) >= len(charged[z]) or len(charged[z]) == d
        independent = set(sorted(independent)[: d - 7])
        L = len(independent)
        assert L >= 1 and 2 * L <= d <= 6 * L + 11 and d - L >= 7
        assert d + L - 2 <= 8 * (L + 1)
        print(
            "charges",
            kind,
            size,
            "high",
            h,
            "degree 11",
            len(eleven),
            "proposals",
            D,
            "selected",
            (d, L),
            flush=True,
        )
        assert all(not nbr[y] & independent for y in independent)
        for y in sorted(independent):
            cut_vertex(y)
            assert len(caps[-1][1]) == 2 and sum(z in f for f in caps[-1][1]) == 1
        cut_vertex(z)
        assert len(caps[-1][1]) == d - L - 2 >= 3
        batches.append((d, L))
    base = tuple(sorted(set().union(*hull)))

    def place(order):
        cells = []
        surf = {}

        def add(c):
            cells.append(tuple(sorted(c)))
            for j in c:
                f = tuple(sorted(set(c) - {j}))
                if f in surf:
                    del surf[f]
                else:
                    a, b = side(f)
                    surf[f] = b if a >> j & 1 else a

        add(order[:4])
        for v in order[4:]:
            for f in [f for f, m in surf.items() if m >> v & 1]:
                add((*f, v))
        return cells

    def expand(cells, step):
        v, patch = step
        return cells + [tuple(sorted((*f, v))) for f in patch]

    if len(base) == 6:
        bchoices = {}
        if caps:
            # Any path of three bases in the first cap specifies a central
            # edge by the pair of sites which changes in the first step.
            f, g, h = next(
                (f, g, h)
                for f, g, h in permutations(caps[-1][1], 3)
                if len(set(f) & set(g)) == len(set(g) & set(h)) == 2
            )
            target = tuple(sorted(set(f) ^ set(g)))
        for cand in permutations(base):
            if cand[:4] != tuple(sorted(cand[:4])):
                continue
            cells = place(cand)
            if len(cells) != 4 or not all(len(row) == 2 for row in dual(cells)):
                continue
            e = tuple(sorted(set.intersection(*map(set, cells))))
            assert len(e) == 2
            bchoices[e] = list(cand)
        assert len(bchoices) == 3
        order = bchoices[target if caps else min(bchoices)]
    else:
        assert len(base) == 4
        order = list(base)
    mesh = place(order)
    for step in reversed(caps):
        order.append(step[0])
        mesh = expand(mesh, step)
        if compact:
            assert triangle_certificate(dual(mesh))
        elif len(order) >= 7:
            adj = dual(mesh)
            two_connected(adj)
            assert triangle_certificate(adj)
    assert set(mesh) == set(place(order))
    assert len(mesh) <= sum(min(j - 3, 8) for j in range(4, n + 1))
    if not compact and kind == "first-degree-five":
        assert len(base) == 6 and order[-1] == 0
    adj = dual(mesh)
    cert = triangle_certificate(adj)
    if n >= 7 or compact:
        assert cert is not None
    if not compact and n >= 5:
        two_connected(adj)
    print(
        kind,
        n,
        "compact" if compact else "connected",
        "seed",
        len(base),
        "cells",
        len(mesh),
        "batches",
        batches,
        "contractions",
        cert,
        flush=True,
    )
    return order


def data():
    ico = []
    for i in range(3):
        for u in (1, -1):
            for v in (2, -2):
                a = [0, u, v]
                ico.append(a[i:] + a[:i])
    octa = [
        [300 * z * int(a == b) for a in range(3)] for b in range(3) for z in (-1, 1)
    ]

    def gp(pts):
        return [
            tuple(10**15 * y + i ** (j + 1) for j, y in enumerate(p))
            for i, p in enumerate(pts)
        ]

    yield gp(octa), "octahedron"
    yield gp(octa + [[101, 101, 101]]), "octahedron and tip"
    yield gp([[330, 60, 60]] + octa), "first-degree-five"
    yield gp(ico), "icosahedron"
    # Two perpendicular chains with all four end degrees equal to 11.
    yield (
        gp(
            [(i, 0, i * i) for i in range(10)]
            + [(0, j, 10000 - j * j) for j in range(10)]
        ),
        "chains",
    )
    # A high pair whose proposed diagonal occurs twice.
    yield (
        gp(
            [(100 * i, 100 * i * i, 0) for i in range(11)]
            + [(50, 67, 100), (50, 67, -100)]
        ),
        "double-diagonal",
    )
    for n in (7, 12, 13, 14, 19, 32, 58):
        yield [(i, i * i, i**3) for i in range(n)], "moment"
    # A suspension with 30 degree-four sites on the rim.
    ring = [(4 * i, 4 * i * i, 0) for i in range(30)] + [(2, 3, 4), (2, 3, -4)]
    yield gp(ring), "suspension"
    for path in sys.argv[1:]:
        p = Path(path)
        yield json.loads(p.read_text())["vertices"], "input-" + p.stem


if __name__ == "__main__":
    rows = []
    for pts, label in data():
        rows.append(
            {
                "name": label,
                "vertices": [list(point) for point in pts],
                "compact": run(pts, label, True),
                "connected": run(pts, label, False),
            }
        )
    if len(sys.argv) == 1:
        stored = (Path(__file__).with_name("orders.txt")).read_text().splitlines()
        assert rows == [json.loads(line) for line in stored]
