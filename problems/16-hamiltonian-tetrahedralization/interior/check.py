"""Replays with exact arithmetic. The large instance is optional."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path

from crosscheck import enumerate_supported
from complete import Surface, boundary, cross, diff, dot

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
ICO = run_path(str(PARENT/'transversals/search/verify.py'))["POINTS"]


def hull(points):
    """List maximal facets by their vertex sets, using supporting planes."""
    out = set()
    for i, j, k in combinations(range(len(points)), 3):
        a, b, c = (points[t] for t in (i, j, k))
        normal = cross(diff(b, a), diff(c, a))
        assert any(normal)
        d = [dot(normal, diff(q, a)) for q in points]
        if max(d) == 0 or min(d) == 0:
            out.add(tuple(v for v, h in enumerate(d) if h == 0))
    return out


def check_path(surface, tets, closed=False):
    """Check the path, full face incidences, volume and completion."""
    cells = [tuple(sorted(t)) for t in tets]
    assert len(set(cells)) == len(cells)
    for t, u in zip(cells, cells[1:]+cells[:int(closed)]):
        assert len(set(t) & set(u)) == 3
    check_cells(surface, cells)


def check_cells(surface, cells):
    assert set().union(*map(set, cells)) == set(range(len(surface.P)))
    assert boundary({t: surface.sign(t) for t in cells}) == surface.T
    face = Counter(f for t in cells for f in combinations(t, 3))
    assert {f for f, k in face.items() if k == 1} == surface.T.keys()
    assert set(face.values()) == {1, 2}

    def volume(t):
        a, b, c, d = (surface.P[i] for i in t)
        return dot(cross(diff(b, a), diff(c, a)), diff(d, a))

    volumes = [abs(volume(t)) for t in cells]
    assert min(volumes) > 0
    assert sum(volumes) == sum(abs(volume((0, *f))) for f in surface.T)
    D = [t for t in cells if surface.degree(t) == 4]
    assert D and surface.complete(D) == set(cells)
    return sum(volumes)


def hamiltonian(cells):
    cells = list(map(set, cells))
    n = len(cells)
    nb = [[j for j, u in enumerate(cells) if len(t & u) == 3] for t in cells]

    @lru_cache(None)
    def go(last, available):
        if not available:
            return (last,)
        for u in nb[last]:
            if available >> u & 1:
                tail = go(u, available ^ (1 << u))
                if tail:
                    return (last, *tail)
        return ()

    for root in range(n):
        result = go(root, (1 << n)-1-(1 << root))
        if result:
            assert sorted(result) == list(range(n))
            assert all(len(cells[i] & cells[j]) == 3 for i, j in zip(result, result[1:]))
            return True
    return False


def single_ico():
    S = Surface(ICO, hull(ICO))
    assert len(list(S.pulls())) == 12
    assert all(S.sign(q) for q in combinations(range(12), 4))
    good = paths = 0
    for q in combinations(range(12), 4):
        if S.degree(q) < 4:
            continue
        edges = [(u, v) for u, v in combinations(q, 2) if u in S.nb[v]]
        deg = [len(S.nb[v].intersection(q)) for v in q]
        tips = [q[i] for i, d in enumerate(deg) if d == 1]
        predicted = (sorted(deg) == [1, 1, 2, 2] and
                     bool(S.nb[tips[0]] & S.nb[tips[1]]))
        mesh = S.complete([q])
        assert predicted == (mesh is not None)
        if mesh:
            assert len(edges) == 3 and len(mesh) == 16
            paths += hamiltonian(sorted(mesh))
            good += 1
    assert good == 60
    print("one interior tetrahedron:", good, "meshes,", paths, "with paths")


def wheel(scale):
    """The rim 01234 corresponds to p, s, x, y, t. Coordinates sum to 14*scale."""
    B = [ [14*scale*int(i == j) for j in range(4)] for i in range(4)]
    ring = (0, 2, 1, 3)
    split = {}
    for i, j in zip(ring, ring[1:]+ring[:1]):
        split[i, j] = split[j, i] = len(B)
        B.append([7*scale+2 if t in (i, j) else -2 for t in range(4)])
    template = [(4, 2, 4), (7, 2, 4), (6, 6, 4), (2, 7, 4), (2, 4, 4), (4, 4, 5)]
    D = []
    for i in range(5):
        D += [(i, (i+1) % 5, i+5), (i, i+5, 5+(i+4) % 5)]
    D += [(5+i, 5+(i+1) % 5, 10) for i in range(5)]
    orders = [(0, 1, 7, 11, 10, 6, 4, 5, 9, 8, 3, 2),
              (2, 5, 9, 8, 3, 0, 1, 7, 11, 10, 6, 4)]
    T, path = [], []
    for k, p in enumerate(ring):
        x = ring[(k+1) % 4]
        y = x ^ 1
        v = [p, split[p, x], x, y, split[p, y]]
        for a, b, h in template:
            v.append(len(B))
            row = [0]*4
            row[p] = (14-a-b)*scale+h
            row[p ^ 1] = -h
            row[x] = a*scale
            row[y] = b*scale
            B.append(row)
        T.extend(tuple(sorted(v[i] for i in f)) for f in D)
        inner = [(p, *(v[i] for i in f)) for f in D if 0 not in f]
        if k == 2:
            path.append((0, 1, 2, 3))
        path.extend(inner[j] for j in reversed(orders[k % 2]))
    points = [tuple(z[:3]) for z in B]
    S = Surface(points, T)
    facets = Counter(map(len, hull(points)))
    assert facets == ({3: 44, 4: 8} if scale == 1 else {3: 60})
    V = check_cells(S, [tuple(sorted(t)) for t in path])
    assert all(len(set(t) & set(u)) == 3 for t, u in zip(path, path[1:]))
    assert len(path) == 49 and S.complete([(0, 1, 2, 3)]) == set(
        tuple(sorted(t)) for t in path)
    print(f"scale {scale}: {dict(facets)}, {len(path)} cells, six-volume {V}")


def empty_test():
    P = [q for q in product((-1, 0, 1), repeat=3) if q.count(0) == 1]
    T = []
    for f in hull(P):
        if len(f) == 3:
            T.append(f)
        else:
            assert len(f) == 4
            i, = (j for j in range(3) if len({P[v][j] for v in f}) == 1)
            a, b = (v for v in f if P[v][(i+1) % 3])
            T.extend((a, b, v) for v in f if v not in (a, b))
    S = Surface(P, T)
    assert not list(S.pulls())
    print("cuboctahedron, fixed diagonals: every completion would require an interior cell")


def isolated_corner():
    P = [(2,0,11),(1,2,10),(-1,2,11),(-2,0,10),(-1,-2,11),(1,-2,10),
         (2,1,-10),(0,2,-10),(-2,1,-10),(-2,-1,-10),(0,-2,-10),(2,-1,-10),
         (0,0,13),(0,0,-12)]
    S = Surface(P, hull(P))
    V = P[:12]+P[13:]
    lower = {tuple(13 if i == 12 else i for i in f) for f in hull(V)}
    cap = lower - S.T.keys()
    assert len(cap) == 4
    cells = [(*f, 13) for f in lower if 13 not in f] + [(*f, 12) for f in cap]
    assert check_cells(S, cells) == 1666
    assert len(cells) == 20 and sum(S.degree(t) == 4 for t in cells) == 5
    assert {x for c in cells if 12 in c for x in c} == S.nb[12] | {12}
    assert S.degree((0, 2, 4, 12)) == 4
    print("isolated corner of an interior cell: 20 cells, 5 of degree four")


def square_test():
    rim = [(0, -48, 0), (0, 48, 0), (-96, 0, 0), (96, 0, 0)]
    half = [(-12, -24, -18), (-12, 24, -18), (12, -24, -18),
            (12, 24, -18), (-16, 0, -20), (16, 0, -20),
            (0, -6, -21), (0, 6, -21)]
    P = rim + half + [(x, y, -z) for x, y, z in half]
    T = hull(P)
    S = Surface(P, T, allow_squares=True)
    s = sum(len(g)-1 for g in S.groups.values())
    assert s == 2
    sets = list(S.completions([]))
    cones = {frozenset(m) for _, m in S.pulls()}
    expect = set(cones)
    for p, q in [(0, 1), (1, 0), (2, 3), (3, 2)]:
        mesh = set()
        for f in T:
            owner = p if max(f) < 12 else q
            if owner not in f:
                mesh.add(tuple(sorted((*f, owner))))
        assert all(S.degree(t) < 4 for t in mesh)
        expect.add(frozenset(mesh))
    assert {frozenset(t) for t in sets} == expect
    q = (0, 1, 2, 6)
    alternatives = list(S.completions([q]))
    assert enumerate_supported(P, None) == set(map(frozenset, sets))
    assert enumerate_supported(P, q) == set(map(frozenset, alternatives))
    assert len(alternatives) == 2 and all(len(m) == 30 for m in alternatives)
    for mesh in alternatives:
        assert {t for t in mesh if S.degree(t) == 4} == {q}
        assert boundary({t: S.sign(t) for t in mesh}) == S.T
    print("four-connected: parameter", s, "with", len(sets),
          "empty-set and", len(alternatives), "single-cell completions")


def large_test():
    data = json.loads((PARENT/"pentagons"/"k26.json").read_text())
    cells = list(map(tuple, data["cycle"]))
    mult = Counter(f for t in cells for f in combinations(t, 3))
    S = Surface(data["vertices"], [f for f, k in mult.items() if k == 1])
    D = [t for t in cells if S.degree(t) == 4]
    assert len(cells) == 3270 and len(D) == 154
    assert len(set().union(*map(set, D))) == 309
    check_path(S, cells, True)
    print("k=26: 154 interior tetrahedra on 309 sites reconstruct 3,270 cells")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--large", action="store_true")
    parser.add_argument("--coordinates", action="store_true")
    args = parser.parse_args()
    if args.coordinates:
        for row in ICO:
            print(*row)
    else:
        square_test()
        single_ico()
        wheel(1)
        wheel(2)
        empty_test()
        isolated_corner()
        if args.large:
            large_test()
