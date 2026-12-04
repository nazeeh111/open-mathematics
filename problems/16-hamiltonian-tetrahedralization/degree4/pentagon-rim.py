"""Degree-five rim pulling. Exact six-point fillings and two integer fixtures."""
from collections import Counter
from itertools import combinations

rim = range(5)
q, x = 0, 5
ports = [{q, i, i + 1} for i in (1, 2, 3)]


def fan(i):
    return [tuple(sorted((i, (i+j) % 5, (i+j+1) % 5))) for j in (1, 2, 3)]


def sign_of_order(labels):
    return (-1) ** sum(a > b for a, b in combinations(labels, 2))


def fillings(near, far):
    # Normalize det(x,i,j,k)>0 for i<j<k. A supporting near triangle
    # separates x from every other rim point. A far triangle does the opposite.
    signs = {}
    for cell in combinations(rim, 4):
        candidates = set()
        for center, side in [(near, 1), (far, -1)]:
            for f in fan(center):
                if set(f) <= set(cell):
                    tip, = set(cell) - set(f)
                    candidates.add(side * sign_of_order((*f, tip)))
        assert len(candidates) == 1
        signs[cell] = candidates.pop()

    def boundary(mesh):
        chain = Counter()
        for cell in mesh:
            orientation = signs.get(cell, -1)  # x is the highest label
            for i in range(4):
                chain[cell[:i] + cell[i+1:]] += orientation * (-1) ** i
        return {face: n for face, n in chain.items() if n}

    def cones(i):
        return [(*f, x) for f in fan(i)]

    target = boundary(cones(q))
    result = []
    for i in rim:
        for mask in range(1 << len(signs)):
            mesh = cones(i) + [cell for j, cell in enumerate(signs) if mask >> j & 1]
            if boundary(mesh) == target:
                result.append(mesh)
    return result


def adjacency(mesh):
    return [{j for j, other in enumerate(mesh) if len(set(cell) & set(other)) == 3}
            for cell in mesh]


def ordered_paths(mesh, order=(), entry=None, exit_side=None):
    """Spanning path whose restriction to the given subset has exactly its order."""
    neighbors = adjacency(mesh)
    ordered = set(order)

    def extend(i, rest, remaining):
        if i in ordered:
            if not remaining or i != remaining[0]:
                return False
            remaining = remaining[1:]
        if not rest:
            return not remaining and (exit_side is None or exit_side <= set(mesh[i]))
        return any(extend(j, rest - {j}, remaining) for j in neighbors[i] & rest)

    nodes = set(range(len(mesh)))
    return any(extend(i, nodes - {i}, tuple(order)) for i in nodes
               if entry is None or entry <= set(mesh[i]))


def determinant(points, a, b, c, d):
    rows = [[v-w for w, v in zip(points[a], points[i])] for i in (b, c, d)]
    r, s, t = rows
    return sum(r[i] * (s[(i+1)%3]*t[(i+2)%3] - s[(i+2)%3]*t[(i+1)%3])
               for i in range(3))


def hull(points, labels):
    facets = set()
    for f in combinations(sorted(labels), 3):
        signs = [determinant(points, *f, d) for d in labels if d not in f]
        assert all(signs), "fixture is not in general position"
        if min(signs) > 0 or max(signs) < 0:
            facets.add(f)
    return facets


def old_cone(points, near):
    old = hull(points, set(range(len(points))) - {x})
    full = hull(points, range(len(points)))
    assert old - full == set(fan(near))
    assert full - old == {tuple(sorted((i, (i+1)%5, x))) for i in rim}
    return {tuple(sorted((q, *f))) for f in old if q not in f}


def main():
    for near in rim:
        for far in [(near-1)%5, (near+1)%5]:
            meshes = fillings(near, far)
            print("near/far centers", near, far, "local fillings", len(meshes))
            if near == 0:
                assert len(meshes) == 1 and len(meshes[0]) == 3
            if near in (1, 4):
                labels = [(0,1,2,3), (1,2,3,5), (1,3,4,5), (0,1,4,5), (0,1,3,4)]
                if near == 4:
                    labels = [tuple(sorted((-i) % 5 if i < 5 else x for i in cell))
                              for cell in labels]
                assert any(set(m) == set(labels) for m in meshes)
                assert ordered_paths(labels, range(5))
                assert ordered_paths(labels[1:], range(4))
            if near in (2, 3):
                left, right = ((1, 2) if near == 2 else (0, 1))
                assert sorted(map(len, meshes)) == [3, 4]
                assert not any(ordered_paths(m, entry=ports[left], exit_side=ports[right])
                               for m in meshes)
                assert all(any(ordered_paths(m, entry=ports[i]) for m in meshes)
                           for i in (left, right))

    points = [(0,0,0), (2,-1,0), (4,1,0), (2,3,-9), (0,2,-7), (1,1,101)]
    old = [(0,1,2,3), (0,2,3,4), (0,1,3,4)]
    assert old_cone(points, 2) == set(old) and ordered_paths(old, range(3))
    for mesh in fillings(2, 1):
        full = [old[0], *mesh, old[-1]]
        assert ordered_paths(full)
        assert not ordered_paths(mesh, entry=ports[1], exit_side=ports[2])

    points = [(1200,300,0), (600,-300,0), (0,0,0), (0,600,-2100),
              (600,900,-2700), (300,300,30300), (201,99,-699), (401,399,-1601)]
    old = [(0,2,3,6), (0,1,2,6), (0,1,3,6), (0,1,3,7), (0,3,4,7), (0,1,4,7)]
    assert old_cone(points, 0) == set(old) and ordered_paths(old, range(6))
    mesh, = fillings(0, 1)
    full = old + mesh
    assert not ordered_paths(full, range(6))  # reversal is equivalent
    assert ordered_paths(full)
    print("Both general-position fixtures passed.")


if __name__ == "__main__":
    main()
