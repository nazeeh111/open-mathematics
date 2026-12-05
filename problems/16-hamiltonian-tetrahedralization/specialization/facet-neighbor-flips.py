"""Both facet-neighbor tournaments on the minimum possible six vertex labels."""

import sys
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from two_facets import facets

orient = run_path(str(root / "obstruction/enumerate.py"))["orient"]
facet = frozenset((0, 1, 2))


def crosses(points, segment, triangle):
    # Cofactor expansion gives the unique affine dependence on these five
    # points. Its positive and negative supports meet in relative interiors.
    labels = [*segment, *triangle]
    co = [
        (-1) ** i * orient(*(points[j] for j in labels[:i] + labels[i + 1 :]))
        for i in range(5)
    ]
    assert all(co)
    return (co[0] > 0) == (co[1] > 0) and all((z > 0) != (co[0] > 0) for z in co[2:])


def check(points, cycle=None):
    faces = set(facets(points))
    assert len(faces) == 8 and facet in faces
    assert all(len(f) == 3 for f in faces)
    assert all(orient(*(points[j] for j in t)) for t in combinations(range(6), 4))
    q = []
    for i in sorted(facet):
        side = facet - {i}
        (neighbor,) = (f for f in faces if f != facet and side <= f)
        (tip,) = neighbor - side
        q.append(tip)
    # Three original corners and three distinct neighbor tips are necessary.
    assert set(q) == {3, 4, 5}
    arcs = {
        (i, j)
        for i, j in permutations(range(3), 2)
        if crosses(points, (j, q[j]), [*sorted(facet - {j}), q[i]])
    }
    assert all(
        ((i, j) in arcs) != ((j, i) in arcs) for i, j in combinations(range(3), 2)
    )
    print("Q =", q, "arcs =", sorted(arcs))
    if cycle:
        ordered = [frozenset(map(int, t)) for t in cycle]
        assert len(ordered) == len(faces) - 1 and set(ordered) == faces - {facet}
        crossed = {x & y for x, y in zip(ordered, ordered[1:] + ordered[:1])}
        assert len(crossed) == len(ordered) and all(len(e) == 2 for e in crossed)
        edges = {frozenset(t) for f in faces for t in combinations(f, 2)}
        leaves = {i for i in q if sum(i in e for e in edges - crossed) == 1}
        assert leaves == {3, 5}
        print(
            "Punctured boundary cycle:",
            " ".join(cycle),
            "; neighbor leaves:",
            sorted(leaves),
        )
    return arcs


def main():
    # Two horizontal triangles. The upper points have planar barycentric
    # coordinates (-5,2,4),(4,-5,2),(2,4,-5) over the lower one.
    cyclic = check([(0, 0, 0), (1, 0, 0), (0, 1, 0), (2, 4, 1), (-5, 2, 1), (4, -5, 1)])
    assert sorted(sum(x == i for x, y in cyclic) for i in range(3)) == [1, 1, 1]
    transitive = check(
        [(0, 0, 0), (6, 0, 0), (0, 6, 0), (-1, 2, 2), (0, 0, 6), (2, -1, 3)],
        ["015", "045", "034", "023", "234", "124", "145"],
    )
    assert sorted(sum(x == i for x, y in transitive) for i in range(3)) == [0, 1, 2]
    patterns = {
        frozenset((perm[i], perm[j]) for i, j in arcs)
        for arcs in [cyclic, transitive]
        for perm in permutations(range(3))
    }
    assert len(patterns) == 8
    # For each pair there are inputs agreeing on the other two comparison
    # outcomes but opposite on this one: all three tests are needed to
    # determine the entire labeled tournament in the worst case.
    for i, j in combinations(range(3), 2):
        assert any(
            t.symmetric_difference({(i, j), (j, i)}) in patterns for t in patterns
        )


if __name__ == "__main__":
    main()
