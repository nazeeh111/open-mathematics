"""Replay separated first two-height flips on an integer icosahedron."""

from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from runpy import run_path

from cycle_heights import verify_support

HERE = Path(__file__).resolve().parent
geo = run_path(str(HERE / "cone-geodesics.py"))


def first(points, facets, z, k):
    values = []
    for f in facets:
        if z in f or k in f:
            continue
        corners = [points[i] for i in sorted(f)]
        num, den = (geo["orient"](*corners, points[i]) for i in (k, z))
        values.append((Fraction(num, den), sorted(f)))
    values.sort()
    assert 0 < values[0][0] < values[1][0]
    tau, f = values[0]
    sides = geo["sides"](points, sorted([z, k, *f]))
    initial = geo["cone"](facets, z)
    old, = (s for s in sides if s <= initial)
    new, = (s for s in sides if s.isdisjoint(initial))
    assert len(old) == 2 and len(new) == 3
    return tau, old, new


def joined(start, moves):
    old, new = set(), set()
    for threshold, a, b in moves:
        assert a <= start and old.isdisjoint(a) and b.isdisjoint(start) and new.isdisjoint(b)
        old.update(a)
        new.update(b)
    return (start - old) | new


def heights(n, z, cuts, factor):
    values = [Fraction(0)] * n
    values[z] = -1
    for k, tau in cuts.items():
        values[k] = -tau * factor
    scale = lcm(*(x.denominator for x in values))
    return [int(x * scale) for x in values]


def support_gaps(points, mesh, weights):
    """Return signed support gaps, scaled by the cell's positive six-volume."""
    result = {}
    for cell in mesh:
        labels = sorted(cell)
        orient = geo["orient"]
        vol = orient(*(points[v] for v in labels))
        for v in range(len(points)):
            if v in cell:
                continue
            total = vol * weights[v]
            for i, t in enumerate(labels):
                sub = [*labels[:i], v, *labels[i + 1:]]
                total -= weights[t] * orient(*(points[j] for j in sub))
            result[cell,v] = total if vol > 0 else -total
    return result


def main():
    points = geo["fixture"]["POINTS"]
    facets = geo["facets"](points)
    n = len(points)
    graph = [{v for f in facets if u in f for v in f} - {u} for u in range(n)]
    assert n == 12 and all(len(g) == 5 for g in graph)
    assert all(geo["orient"](*(points[i] for i in t)) for t in combinations(range(n), 4))
    tests = 0
    strict_checks = 0
    wall_checks = 0
    wall_ties = 0
    best = None
    overlap = None
    disjoint_conflict = None
    for z in range(n):
        start = geo["cone"](facets, z)
        moves = {k: first(points, facets, z, k) for k in range(n) if k != z}
        for k, j in combinations(moves, 2):
            if j in graph[k]:
                continue
            M, N = moves[k], moves[j]
            cuts = {k: M[0], j: N[0]}
            if not graph[k].isdisjoint(graph[j]):
                if len(M[1] & N[1]) == 1 and overlap is None:
                    overlap = z, k, j, sorted(map(sorted, M[1] & N[1]))
                if M[1].isdisjoint(N[1]) and disjoint_conflict is None:
                    gaps = support_gaps(points, start, heights(n, z, cuts, 1))
                    bad = next(((c,v) for (c,v), value in gaps.items() if value < 0), None)
                    if bad:
                        disjoint_conflict = z, k, j, sorted(bad[0]), bad[1]
                continue
            gaps = support_gaps(points, start, heights(n, z, cuts, 1))
            assert min(gaps.values()) == 0
            ties = {(t, v) for (t, v), value in gaps.items() if value == 0}
            expected = set()
            for move in (M, N):
                a,b = move[1]
                expected.update((t,v) for t,u in ((a,b),(b,a)) for v in u-t)
            assert ties == expected
            wall_checks += len(gaps)
            wall_ties += len(ties)
            mesh = joined(start, [M, N])
            weights = heights(n, z, cuts, Fraction(1000001, 1000000))
            assert sum(h != 0 for h in weights) == 3
            verify_support(points, mesh, weights)
            strict_checks += len(mesh) * (n - 4)
            tests += 1
            if best is None:
                best = z,k,j,cuts,len(mesh)
    assert tests == 60 and overlap is not None and disjoint_conflict is not None
    print(f"{tests} separated target pairs with a prescribed apex: {strict_checks} strict lower inequalities.")
    print(f"At their walls: {wall_checks} nonnegative support comparisons, of which {wall_ties} are equalities.")
    z,k,j,cuts,size = best
    print(f"Example: apex {z}, targets {k},{j}, first ratios {cuts[k]}, {cuts[j]}, {size} final cells.")
    print("Distance-two overlap (apex, targets, common old cells):", overlap)
    print("Distance-two disjoint flips failing at the wall (apex, targets, old cell, vertex below plane):", disjoint_conflict)


if __name__ == "__main__":
    main()
