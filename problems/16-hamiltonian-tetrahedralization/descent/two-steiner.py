"""Two minimal-degree interior Steiner points can resist simultaneous Hamilton descent."""

import sys
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from two_facets import facets

enum = run_path(str(ROOT / "obstruction/enumerate.py"))


def cells(*names):
    return [frozenset(map(int, name)) for name in names]


def subdivision(t, s):
    return {(t - {v}) | {s} for v in t}


def check_order(mesh, order, close=False):
    assert len(order) == len(mesh) and set(order) == mesh
    assert all(
        len(x & y) == 3 for x, y in pairwise(order + ([order[0]] if close else []))
    )


def volume(points, t):
    return enum["orient"](*(points[i] for i in t))


def interior(points, t, s):
    assert all(
        volume(points, t) * volume(points, t[:i] + (s,) + t[i + 1 :]) > 0
        for i in range(4)
    )


def check_tiling(points, mesh, boundary):
    # Circuit test for all vertices, including interior ones (singleton
    # positive or negative sides are possible). Nonzero 4-minors suffice.
    assert all(volume(points, t) for t in combinations(range(len(points)), 4))
    for t in combinations(range(len(points)), 5):
        coeff = [(-1) ** i * volume(points, t[:i] + t[i + 1 :]) for i in range(5)]
        plus = frozenset(v for v, k in zip(t, coeff) if k > 0)
        minus = frozenset(t) - plus
        assert not any(plus <= x and minus <= y for x in mesh for y in mesh if x != y)
    counts = Counter(frozenset(f) for t in mesh for f in combinations(t, 3))
    assert {f for f, k in counts.items() if k == 1} == boundary
    assert all(k in (1, 2) for k in counts.values())
    # Cone the boundary to hull vertex 0. Its incident triangles contribute
    # zero; all other cones have disjoint interiors and cover the hull.
    assert sum(abs(volume(points, tuple(t))) for t in mesh) == sum(
        abs(volume(points, (*f, 0))) for f in boundary
    )


def enumerate_vertex_meshes(points):
    ts, c, i, n = enum["complex_data"](points)
    return {
        frozenset(frozenset(ts[k]) for k in row)
        for row in enum["triangulations"](c, i, n)
    }


def check_stacks(points, start, visible):
    hull = set(facets(points[:start]))
    for i, lost in enumerate(visible, start):
        new = set(facets(points[: i + 1]))
        assert hull - new == set(cells(*lost))
        assert len(new) == 2 * (i + 1) - 4 and set().union(*new) == set(range(i + 1))
        hull = new
    return hull


def double():
    points = [
        (12, 0, 0),
        (-4, 12, -4),
        (-12, 0, 0),
        (-4, -16, 0),
        (0, -4, 12),
        (0, -4, -12),
        (4, 7, -2),
        (-9, -8, -1),
        (2, 1, -1),
        (-5, -7, 1),
    ]
    initial = set(facets(points[:6]))
    assert initial == {
        frozenset((pole, i, (i + 1) % 4)) for pole in (4, 5) for i in range(4)
    }
    boundary = check_stacks(points, 6, [("014", "015"), ("234", "235")])
    assert set(facets(points)) == boundary
    U, V = cells("0145", "2345")
    frozen = set(cells("1245", "0345", "0146", "0156", "2347", "2357"))
    base = frozen | {U, V}
    check_tiling(points[:8], base, boundary)
    interior(points, tuple(sorted(U)), 8)
    interior(points, tuple(sorted(V)), 9)
    su, sv = subdivision(U, 8), subdivision(V, 9)
    total = frozen | su | sv
    for s, t in ((8, U), (9, V)):
        assert set().union(*(c - {s} for c in total if s in c)) == t
    check_tiling(points, total, boundary)
    check_order(
        total,
        cells(
            "0146",
            "0156",
            "0158",
            "0458",
            "0345",
            "3459",
            "2349",
            "2347",
            "2357",
            "2359",
            "2459",
            "1245",
            "1458",
            "0148",
        ),
        close=True,
    )
    check_order(
        frozen | {U} | sv,
        cells(
            "0146",
            "0156",
            "0145",
            "0345",
            "3459",
            "2349",
            "2347",
            "2357",
            "2359",
            "2459",
            "1245",
        ),
    )
    check_order(
        frozen | su | {V},
        cells(
            "0345",
            "0458",
            "0148",
            "0146",
            "0156",
            "0158",
            "1458",
            "1245",
            "2345",
            "2347",
            "2357",
        ),
    )
    options = enumerate_vertex_meshes(points[:8])
    assert len(options) == 132 and {m for m in options if frozen <= m} == {
        frozenset(base)
    }
    assert enum["path_in_dual"](list(base)) is None
    free = cells("0124", "0146", "0156", "0125", "0245", "0345", "2345", "2347", "2357")
    assert frozenset(free) in options and frozen - set(free) == set(cells("1245"))
    check_order(set(free), free)
    print("14-cell cycle; both one-point removals give 11-cell paths.")
    print(
        "Exactly one of 132 vertex meshes keeps all six frozen cells. It has no path. One cell loss suffices."
    )


def single():
    points = [
        (0, 0, 0),
        (12, 0, 0),
        (0, 12, 0),
        (0, 0, 12),
        (4, 4, -1),
        (3, -1, 4),
        (-1, 7, 7),
        (2, 3, 2),
    ]
    boundary = check_stacks(points, 4, [("012",), ("013",), ("023", "123")])
    (core,) = cells("0123")
    interior(points, (0, 1, 2, 3), 7)
    fixed = set(cells("0124", "0135", "0236", "1236"))
    mesh = fixed | subdivision(core, 7)
    check_tiling(points, mesh, boundary)
    check_order(
        mesh, cells("0124", "0127", "0237", "0236", "1236", "1237", "0137", "0135")
    )
    options = enumerate_vertex_meshes(points[:7])
    assert {m for m in options if fixed <= m} == {frozenset(fixed | {core})}
    assert enum["path_in_dual"](list(fixed | {core})) is None
    assert any(enum["path_in_dual"](list(m)) is not None for m in options)
    print(
        "One-point path example: degree four, unique frozen completion, no Hamiltonian path there."
    )


if __name__ == "__main__":
    double()
    single()
