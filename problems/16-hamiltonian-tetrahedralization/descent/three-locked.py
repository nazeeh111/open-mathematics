"""Simultaneous failure of the three degree-five stars of one puncture."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "obstruction"))
from enumerate import complex_data, orient, path_in_dual, triangulations

POINTS = {
    "u": (200, 200, 200), "a": (0, 0, 0), "b": (600, 0, 0), "c": (0, 600, 0),
    "X": (1500, -600, 100), "Y": (-300, 1500, 100), "Z": (-600, -300, 100),
    "A": (300, -309, 65), "B": (607, 303, 66), "C": (-311, 609, 67),
    "t": (452, -457, 101), "l": (721, -285, 135), "r": (18, -185, 134),
}
FACETS = "AXa AXt AZa AZt BXY BXb BYb CYZ CYc CZc XYu Xab Xlt Xlu YZu Ybc Zac Zrt Zru abc ltu rtu"
PUNCTURED = "Xlt AXt AXa Xab BXb BXY BYb Ybc CYc CYZ CZc Zac AZa AZt Zrt"
# Begin at the final punctured triangle, cross its rt side, and traverse the star of u.
APEX_ROW = "rtu ltu Xlu XYu YZu Zru"
CORNERS = {"a": "bcZAX", "b": "caXBY", "c": "abYCZ"}
PAIRINGS = ((1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3))


def facets(labels):
    result = set()
    for face in combinations(labels, 3):
        signs = {orient(*(POINTS[v] for v in (*face, w))) > 0
                 for w in labels if w not in face}
        if len(signs) == 1:
            result.add(frozenset(face))
    return result


def cone(faces, apex):
    return {face | {apex} for face in faces if apex not in face}


def path_check(order, expected, intersection):
    assert len(order) == len(set(order)) and set(order) == expected
    assert all(len(a & b) == intersection for a, b in zip(order, order[1:]))


def has_linkage(mesh, ports, pairing):
    cells = tuple(mesh)
    owners = [next(i for i, cell in enumerate(cells) if port <= cell)
              for port in ports]
    adj = [[j for j, other in enumerate(cells) if len(cell & other) == 3]
           for cell in cells]
    first, second, third, fourth = [owners[i] for i in pairing]

    def visit(i, target, used, last):
        if i == target:
            if last:
                return len(used) == len(cells)
            return third not in used and visit(third, fourth, used | {third}, True)
        return any(visit(j, target, used | {j}, last) for j in adj[i] if j not in used)

    return visit(first, second, {first}, False)


def check_corner(z, ring, whole_cone):
    labels = "u" + z + ring
    subhull_cone = cone(facets(labels), "u")
    ports = [frozenset(("u", ring[i], ring[(i+1) % 5])) for i in range(5)]
    star = {port | {z} for port in ports}
    assert star <= subhull_cone and star <= whole_cone
    fixed = subhull_cone - star
    # Each new vertex is extreme, so no vertex beyond these seven can lie
    # in their five-cell patch. Conversely every local filling glues to
    # the stored exterior of the original cone of the seven-point hull.
    tets, compat, interior, incidence = complex_data([POINTS[k] for k in labels])
    named = [frozenset(labels[i] for i in tet) for tet in tets]
    fillings = set()
    for record in triangulations(compat, interior, incidence):
        mesh = frozenset(named[i] for i in record)
        if fixed <= mesh:
            fillings.add(mesh - fixed)
    available = {p for p in PAIRINGS if any(has_linkage(m, ports, p) for m in fillings)}
    assert len(fillings) == 7 and available == {(1, 4, 2, 3)}
    assert all(path_in_dual(list((whole_cone - star) | m)) is None for m in fillings)
    print(z, "has 7 fillings; only 14|23; none repairs the complete cone")


def main():
    assert all(orient(*(POINTS[v] for v in tet)) != 0 for tet in combinations(POINTS, 4))
    f = facets(POINTS)
    assert f == set(map(frozenset, FACETS.split()))
    full = cone(f, "u")
    puncture = frozenset("abc")
    old = list(map(frozenset, PUNCTURED.split()))
    row = list(map(frozenset, APEX_ROW.split()))
    path_check(old + row, f - {puncture}, 2)
    path_check([face | {"u"} for face in old], full - {puncture | {"u"}}, 3)
    assert len(full) == 16 and path_in_dual(list(full)) is None
    for z, ring in CORNERS.items():
        assert {face for face in f if z in face} == {
            frozenset((z, v, ring[(i+1) % 5])) for i, v in enumerate(ring)}
        check_corner(z, ring, full)
        trial = cone(f, z)
        path = path_in_dual(list(trial))
        assert path and len(trial) == 17
        path_check(path, trial, 3)
    print("The 13-point hull is in general position; each of a,b,c gives a 17-cell Hamiltonian cone.")


if __name__ == "__main__":
    main()
