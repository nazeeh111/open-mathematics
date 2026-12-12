"""Independent finite checks for the double cap. Standard library, Python 3.10+."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
from runpy import run_path

from construct import Geometry as Input, audit, construct

HERE = Path(__file__).resolve().parent
Geometry = run_path(str(HERE.parent / "routing" / "verify.py"))["Geometry"]


def labels(text):
    return tuple(tuple(map(int, v)) for v in text.split())


def incidence(mesh):
    owners = defaultdict(list)
    for i, cell in enumerate(mesh):
        for f in combinations(cell, 3):
            owners[f].append(i)
    return owners


def power(items):
    items = tuple(items)
    return (s for k in range(len(items)+1) for s in combinations(items, k))


def forest(order, edges):
    """Disjoint-set test, including two parallel edges as a cycle."""
    color = list(range(order))
    for i, j in edges:
        a, b = color[i], color[j]
        if a == b:
            return False
        color = [a if x == b else x for x in color]
    return True


def covers(mesh, outer):
    """No routing recursion. Select any subset of internal and free base faces."""
    owners = incidence(mesh)
    assert all(len(row) in (1, 2) for row in owners.values())
    assert all(len(owners[f]) == 1 for f in outer)
    inside = {f for f, row in owners.items() if len(row) == 2}
    base = set(owners) - inside - set(outer)
    for choice in power(inside):
        if not forest(len(mesh), [owners[f] for f in choice]):
            continue
        for flags in power(base):
            active = set(choice+flags)
            for j in range(1 << len(outer)):
                used = active | {f for i, f in enumerate(outer) if (j >> i) & 1}
                degrees = Counter(i for f in used for i in owners[f])
                if all(degrees[i] == 2 for i in range(len(mesh))):
                    yield j


QUADS = [
    ("045 014 124 035 235 245",
     ["0125 0235 0145 1245", "0124 0235 0245", "0124 0234 0345 2345"],
     [51, 46, 51]),
    ("045 014 124 035 235 245",
     ["0135 1235 0145 1245", "0135 1234 0145 1345 2345", "0134 1234 0345 2345"],
     [48, 64, 48]),
    ("045 014 124 234 035 345",
     ["0125 0235 0145 1245 2345", "0124 0235 0245 2345", "0124 0234 0345"],
     [57, 57, 42]),
]


def quadrilaterals():
    for group, (rim, variants, counts) in enumerate(QUADS):
        families = [set(covers(labels(v), labels(rim))) for v in variants]
        assert list(map(len, families)) == counts
        assert set.union(*families) == set(range(64))
        print("quadrilateral", group+1, "counts", counts, "union 64")
        if group == 0:
            exclusive = [F - set.union(*(B for B in families if B is not F))
                         for F in families]
            assert exclusive == [{6}, {0, 11, 52, 63}, {24}]


def exterior_matchings(S):
    if not S:
        yield ()
        return
    x, *rest = S
    for y in rest:
        for m in exterior_matchings([z for z in rest if z != y]):
            yield ((x, y),) + m


def connected(owners, order, selected, partners):
    """Suppress the prescribed exterior paths. Count loops and multiplicities."""
    edges = [owners[f] for f in selected]
    edges += [(owners[a][0], owners[b][0]) for a, b in partners]
    degree = Counter(i for edge in edges for i in edge)
    if not all(degree[i] == 2 for i in range(order)):
        return False
    # A connected two-regular multigraph becomes a tree after one edge is cut.
    return forest(order, edges[1:])


def patch_cell_systems(mesh, marks):
    owners = incidence(mesh)
    shared = [f for f, row in owners.items() if len(row) == 2]
    # Every still-uncovered incidence is matched once, in a fixed cell
    # order. Choosing all forward neighbors leaves a disjoint recursion.
    demand = [2]*len(mesh)
    for f in marks:
        demand[owners[f][0]] -= 1
    choices = [[] for _ in mesh]
    for f in shared:
        i, j = owners[f]
        choices[i].append((f, j))

    def cover(i, deficits, selected):
        if i == len(mesh):
            yield selected
            return
        if deficits[i] < 0:
            return
        for group in combinations(choices[i], deficits[i]):
            rem = list(deficits)
            for f, j in group:
                rem[j] -= 1
            yield from cover(i+1, rem, selected+tuple(f for f, j in group))

    yield from cover(0, demand, ())


def eight():
    data = json.loads((HERE / "eight.json").read_text())
    points, marks = data["vertices"], tuple(map(tuple, data["marks"]))
    g = Geometry(dict(enumerate(points)))
    assert all(g.vol.values()) and len(g.vol) == 70
    F = g.facets()
    assert F == set(labels("034 036 045 057 067 123 125 136 157 167 234 245"))
    T = labels("0345 0135 0136 0157 0167 1235 2345")
    cone = tuple(tuple(sorted((0, *f))) for f in F if 0 not in f)
    assert set(g.boundary(cone)) == F and g.volume(cone) == 953
    g.check(cone, T)

    for x in range(8):
        smaller = Geometry({i: p for i, p in enumerate(points) if i != x})
        bases = smaller.facets() - F
        cap = tuple(tuple(sorted((x, *f))) for f in bases)
        outer = sorted(f for f in F if x in f)
        mask = sum(1 << i for i, f in enumerate(outer) if f in marks)
        assert mask not in set(covers(cap, outer))
    print("eight vertices: each of eight one-vertex caps fails the given marking")

    # Enumerate against the entire oriented hull, without fixing a cap.
    meshes = list(g.fillings(cone, ()))
    assert len({frozenset(w) for w in meshes}) == len(meshes) == 128
    for markset in (marks, tuple(sorted(F-set(marks)))):
        matchings = list(exterior_matchings(markset))
        assert len(matchings) == 15
        counts, degrees, universal = [0]*15, 0, []
        for w in meshes:
            owners = incidence(w)
            assignments = list(patch_cell_systems(w, markset))
            degrees += bool(assignments)
            success = [any(connected(owners, len(w), chosen, m)
                           for chosen in assignments) for m in matchings]
            for i, ok in enumerate(success):
                counts[i] += ok
            if all(success):
                universal.append(set(w))
        assert universal == [set(T)]
        assert degrees == 10 and min(counts) == 1 and max(counts) == 10
        print(f"eight vertices: {len(meshes)} fillings, {degrees} degree solutions, "
              f"1 universal mesh for {len(matchings)} pairings, counts {counts}")

    geom = Input(points)
    cells, selected, trace = construct(geom, set(marks))
    assert len(trace[0]) == 2
    result = audit(geom, set(marks), cells, selected)
    assert result["paths"] == 3 and not result["cycle_lengths"]
    print("adaptive construction", result)


def nonsimplicial():
    points = [(0,0,-3), (3,0,0), (0,0,3), (0,3,0), (-3,-6,0), (-6,-3,1), (2,2,-1)]
    g = Geometry(dict(enumerate(points)))
    assert [f for f, v in g.vol.items() if not v] == [(1,2,3,6)]
    F = g.facets()
    assert F == set(labels("014 016 035 036 045 1236 124 235 245"))
    H = Geometry({i: points[i] for i in (0,1,2,3,6)})
    assert H.facets() == set(labels("012 023 016 036 1236"))
    base = labels("0126 0236")
    shell = labels(QUADS[0][1][1])
    cone = labels("0126 0236 0124 0235 0245")
    assert set(g.boundary(cone)) == set(labels("014 016 035 036 045 126 236 124 235 245"))
    for f in F:
        if len(f) == 3:
            assert len(set(g.side(f, i) > 0 for i in g.V if i not in f)) == 1
    for v in (4, 5):
        for f in labels("012 023"):
            assert all(g.side(f, v)*g.side(f, i) < 0 for i in H.V if i not in f)
    ref = tuple(tuple(sorted((0, *f))) for f in labels("126 236 124 235 245"))
    g.check(ref, base+shell)
    solutions = list(g.fillings(shell, base))
    assert {frozenset(w) for w in solutions} == {frozenset(labels(v)) for v in QUADS[0][1]}
    cycle = labels("0126 0124 0245 0235 0236")
    assert all(len(set(a)&set(b)) == 3 for a, b in zip(cycle, cycle[1:]+cycle[:1]))
    print("polygonal example: 3 shell fillings, 5-cell cycle, normalized volume", g.volume(cycle))


def octahedron():
    pairs = [(0,1), (2,3), (4,5)]
    f = [(0,2,4), (1,3,5)]
    for x, y in pairs:
        rest = [p for p in pairs if p != (x, y)]
        t = tuple(tuple(sorted((x, y, i, j))) for i in rest[0] for j in rest[1])
        assert not any(patch_cell_systems(t, f))
    print("regular octahedron: opposite marks fail in all three meshes")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    quadrilaterals()
    eight()
    nonsimplicial()
    octahedron()
