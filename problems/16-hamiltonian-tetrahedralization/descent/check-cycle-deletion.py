"""Exhaustively test retained-cell cycle-to-path deletions on four small integer hulls."""

from collections import Counter
from itertools import combinations, pairwise, product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
enum = run_path(str(HERE.parent / "obstruction" / "enumerate.py"))


def meshes(points, labels):
    tets, compatible, interior, incidence = enum["complex_data"]([points[i] for i in labels])
    named = [frozenset(labels[j] for j in t) for t in tets]
    return {
        frozenset(named[i] for i in row)
        for row in enum["triangulations"](compatible, interior, incidence)
    }


def has_cycle(mesh):
    if len(mesh) < 3:
        return False
    adj = {t: {s for s in mesh if len(s & t) == 3} for t in mesh}
    start = min(mesh, key=lambda t: (len(adj[t]), sorted(t)))

    def visit(t, left):
        if not left:
            return start in adj[t]
        return any(visit(s, left - {s}) for s in left & adj[t])

    return visit(start, mesh - {start})


def path_bearing(mesh):
    order = enum["path_in_dual"](list(mesh))
    if order is None:
        return False
    assert set(order) == mesh and len(order) == len(mesh)
    assert all(len(t & s) == 3 for t, s in pairwise(order))
    return True


def census(name, points, blocked=None):
    labels = list(range(len(points)))
    original = meshes(points, labels)
    cycles = [m for m in original if has_cycle(m)]
    assert cycles
    degrees = Counter()
    blocked_seen = False
    for x in labels:
        remaining = [i for i in labels if i != x]
        if not any(enum["orient"](*(points[i] for i in t)) for t in combinations(remaining, 4)):
            continue
        completions = meshes(points, remaining)
        good = [m for m in completions if path_bearing(m)]
        for mesh in cycles:
            neighbors = frozenset().union(*(t for t in mesh if x in t)) - {x}
            retained = frozenset(t for t in mesh if x not in t)
            if len(neighbors) <= 5:
                assert any(retained <= new for new in good), (name, x, mesh)
                degrees[len(neighbors)] += 1
            if blocked is not None and (x, mesh) == blocked:
                assert len(neighbors) == 6 and len(completions) == 25 and good
                assert not any(retained <= new for new in completions)
                blocked_seen = True
    assert blocked is None or blocked_seen
    print(f"{name}: {len(original)} meshes, {len(cycles)} cyclic; successful deletions "
          f"by mesh degree {dict(sorted(degrees.items()))}")
    return degrees


def main():
    cube = list(product((0, 1), repeat=3))
    octahedron = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    two_spokes = [(-8, 0, 0), (8, 0, 0), (0, 2, 10), (0, 10, 0), (0, 2, -10),
                  (-5, 5, -1), (5, 0, -5), (-1, 1, 6)]
    control = run_path(str(HERE / "cyclic-deletion.py"))
    scaled = [tuple(1000 * a for a in p) for p in control["raw"]]
    six_neighbors = scaled + [(8054, -1009, 2001)]
    blocked_mesh = frozenset(control["path"] + [frozenset((0, 2, 3, 7)), frozenset((0, 3, 4, 7))])
    total = Counter()
    for name, points in [("octahedron", octahedron), ("cube", cube),
                         ("two-spoke hull", two_spokes), ("six-neighbor control", six_neighbors)]:
        total.update(census(name, points, (6, blocked_mesh) if points is six_neighbors else None))
    assert total == {4: 152, 5: 320}
    print(f"{sum(total.values())} eligible cyclic-mesh deletions passed. "
          "Six-neighbor control: all 25 deletion meshes exclude the retained cells.")


if __name__ == "__main__":
    main()
