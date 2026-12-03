"""Replay the two-plane constructions on exact integer-coordinate examples."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path[:0] = [str(root / "simple"), str(root / "specialization")]
from check import validate
from cone import incidence, perimeter
from single_polygon_cycle import strip
from two_facets import facets as supporting_facets, walk_cycle


def facet_data(points):
    face_sets = supporting_facets(points)
    faces = [walk_cycle(sorted(f), lambda a, b: any(
        g != f and {a, b} <= g for g in face_sets)) for f in face_sets]
    owners, incident = incidence(faces)
    return face_sets, faces, owners, incident


def missing_interval(face_sets, cycle, apex):
    first, = (i for i in range(len(cycle))
              if apex not in face_sets[cycle[i]] and apex in face_sets[cycle[i - 1]])
    order = []
    for j in cycle[first:] + cycle[:first]:
        if apex in face_sets[j]:
            break
        order.append(j)
    return order


def check_order(points, face_sets, faces, order, apex):
    assert set(order) == {i for i, f in enumerate(faces) if apex not in f}
    cells = []
    for k, i in enumerate(order):
        boundary = perimeter(faces[i])
        entry = tuple(sorted(face_sets[i] & face_sets[order[k-1]])) if k else None
        exit_side = (tuple(sorted(face_sets[i] & face_sets[order[k+1]]))
                     if k + 1 < len(order) else None)
        if entry is None:
            entry = next(e for e in boundary if e != exit_side)
        if exit_side is None:
            exit_side = next(e for e in boundary if e != entry)
        cells.extend((apex, *t) for t in strip(faces[i], entry, exit_side))
    return validate(faces, {"apex": apex, "tetrahedra": cells}, points)


def check(points, group, supported):
    face_sets, faces, edges, _ = facet_data(points)
    group = set(group)
    complement = set(range(len(points))) - group
    mixed = {i for i, face in enumerate(face_sets) if face & group and face & complement}
    cross = {(i, j): edge for edge, (i, j) in edges.items() if len(set(edge) & group) == 1}
    neighbors = {i: set() for i in mixed}
    for i, j in cross:
        neighbors[i].add(j)
        neighbors[j].add(i)
    assert all(len(ns) == 2 for ns in neighbors.values())
    cycle = walk_cycle(sorted(mixed), lambda i, j: j in neighbors[i])
    if supported:
        assert len(mixed) + 1 == len(faces) and frozenset(group) in face_sets
        apices = sorted(group)
    else:
        assert len(mixed) == len(faces)
        mono = [e for e in edges if set(e) <= group or set(e) <= complement]
        apices = sorted(v for v in range(len(points)) if sum(v in e for e in mono) == 1)
        assert len(apices) == 4

    return len(mixed), [check_order(points, face_sets, faces,
                                    missing_interval(face_sets, cycle, a), a) for a in apices]


def check_nested():
    a = [(-2, 0, -2), (2, 0, -2), (2, 0, 2), (-2, 0, 2)]
    b = [(0, y, z) for y, z in [(-2, -3), (2, -3), (4, 0), (2, 3), (-2, 3), (-4, 0)]]
    points = a + b
    face_sets, faces, edges, incident = facet_data(points)
    inner, outer = set(range(len(a))), set(range(len(a), len(points)))
    assert len(b) > 2 * len(a) - 4 and min(map(len, incident.values())) == 4
    cross = {tuple(sorted(pair)) for edge, pair in edges.items() if len(set(edge) & outer) == 1}
    cycles = []
    for sign in [-1, 1]:
        group = [i for i, f in enumerate(face_sets)
                 if all(points[v][0] * sign > 0 for v in f & inner)]
        cycles.append(walk_cycle(group, lambda i, j: tuple(sorted((i, j))) in cross))

    sizes = []
    for v in sorted(outer):
        if len(incident[v]) != 4:
            continue
        adjacent = [w for w in outer if tuple(sorted((v, w))) in edges]
        assert len(adjacent) == 2
        for apex in adjacent:
            other, = set(adjacent) - {apex}
            paths = []
            for cycle in cycles:
                path = missing_interval(face_sets, cycle, apex)
                if {v, other} <= face_sets[path[0]]:
                    path.reverse()
                assert {v, other} <= face_sets[path[-1]]
                paths.append(path)
            order = paths[0] + paths[1][::-1]
            sizes.append(check_order(points, face_sets, faces, order, apex))
    assert sizes
    return len(sizes), sizes


if __name__ == "__main__":
    a = [(-2, -2, 0), (-2, 2, 0), (2, 2, 0), (2, -2, 0)]
    b = [(0, -3, 2), (0, 3, 2), (0, 0, 5)]
    print("One supporting plane:", check(a + b, range(4), True))
    a = [(-2, 0, -2), (2, 0, -2), (2, 0, 2), (-2, 0, 2)]
    for name, zmin in [("Interleaving intervals", 0), ("Disjoint intervals", 3)]:
        b = [(0, -2, zmin), (0, 2, zmin), (0, 2, zmin + 4), (0, -2, zmin + 4)]
        print(name + ":", check(a + b, range(4), False))
    print("Strictly nested, degree-four joins:", check_nested())
