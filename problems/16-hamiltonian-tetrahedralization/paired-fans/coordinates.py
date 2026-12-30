"""Two integer-coordinate tests with an octagonal bipyramid.

The checker constructs the tetrahedra, verifies the old cycles, expands
the exterior paths in the order returned by pairs.py and tests all
face adjacencies, supporting planes, cell intersections and volumes.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise

from pairs import construct

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

M = 8
A, B = -1, -2
RIM = [(-3, -1), (-1, -3), (1, -3), (3, -1),
       (3, 1), (1, 3), (-1, 3), (-3, 1)]


def det(x, y, z, w):
    (a, b, c), (d, e, f), (g, h, i) = [
        tuple(u-v for u, v in zip(p, w)) for p in (x, y, z)]
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def interior_disjoint(q, t, u):
    # Clip every edge of each tetrahedron by the four halfspaces
    # of the other. A surviving edge portion must be the shared face
    # of that edge. Repeat from both directions.
    for i, j in combinations(t, 2):
        lo, hi = Fraction(0), Fraction(1)
        for x in u:
            f = [q[y] for y in u if y != x]
            s = det(*f, q[x])
            a, b = (s * det(*f, q[z]) for z in (i, j))
            if a < 0 and b < 0:
                hi = -1
                break
            if a < 0:
                lo = max(lo, Fraction(-a, b-a))
            if b < 0:
                hi = min(hi, Fraction(a, a-b))
        if i in u or j in u:
            assert (lo, hi) == (int(i not in u), int(j in u))
        else:
            assert hi < lo


def verify(q, mesh):
    assert len(set(mesh)) == len(mesh)
    incidence = defaultdict(list)
    volume = 0
    for c in mesh:
        value = abs(det(*(q[i] for i in c)))
        assert value
        volume += value
        for i in c:
            incidence[c-{i}].append(i)
    hull = set()
    for face, heads in incidence.items():
        coords = [q[x] for x in face]
        if len(heads) == 1:
            signs = [det(*coords, q[y]) for y in q.keys() - face]
            assert min(signs) > 0 or max(signs) < 0
            hull.add(face)
        else:
            assert len(heads) == 2
            i, j = heads
            assert det(*coords, q[i])*det(*coords, q[j]) < 0
    assert len(hull) == 2*len(q)-4
    assert set().union(*hull) == q.keys()
    assert volume == sum(abs(det(*(q[i] for i in f), q[A])) for f in hull)
    for t, u in combinations(mesh, 2):
        interior_disjoint(q, t, u)
        interior_disjoint(q, u, t)
    return hull, volume


def coordinates():
    return {A: (0, 0, 300), B: (0, 0, -300),
            **{i: (100*x, 100*y, 0) for i, (x, y) in enumerate(RIM)}}


def surfaces():
    return [frozenset((i, (i+1) % M, p)) for i in range(M) for p in (A, B)]


def vertical():
    q = coordinates()
    ports = surfaces()
    # The new cap at 8 sees top sides 0,1,2. The remaining points
    # see both triangles of just one rim side each.
    q[8] = (0, -40, 280)
    paths = [[ports[j] | {8} for j in (0, 2, 4)]]
    marks = [(0, 4)]
    for i in range(3, M):
        x, y, _ = (sum(v)//2 for v in zip(q[i], q[(i+1) % M]))
        q[6+i] = (x*101//100, y*101//100, 0)
        marks.append((2*i, 2*i+1))
        paths.append([ports[j] | {6+i} for j in marks[-1]])
    return q, marks, paths


def alternating():
    q = coordinates()
    ports = surfaces()
    paths, marks = [], []
    for i in range(M):
        row = i % 2
        x, y = RIM[i]
        q[8+i] = (51*x, 51*y, (-1)**row * 150)
        marks.append((2*((i-1) % M)+row, 2*i+row))
        paths.append([ports[j] | {8+i} for j in marks[-1]])
    return q, marks, paths


def run(generator):
    q, marks, paths = generator()
    surfaces_now = surfaces()
    for (a, b), path in zip(marks, paths):
        assert surfaces_now[a] <= path[0] and surfaces_now[b] <= path[-1]
        assert all(len(u & v) == 3 for u, v in pairwise(path))
    axial = [frozenset((A, B, i, (i+1) % M)) for i in range(M)]
    old = axial + sum(paths, [])
    before = verify(q, old)
    if generator == vertical:
        circuits = [axial[:3]+paths[0][::-1]]
        circuits += [[t]+p for t, p in zip(axial[3:], paths[1:])]
        assert len(circuits) == 6
    else:
        circuits = [sum(([axial[i-1]]+p for i, p in enumerate(paths)), [])]
    used = sum(circuits, [])
    assert len(used) == len(old) and set(used) == set(old)
    for cycle in circuits:
        assert all(len(u & v) == 3 for u, v in zip(cycle, cycle[1:]+cycle[:1]))

    suggested = construct(M, marks)
    walk = []
    for k, u in enumerate(suggested):
        if isinstance(u, frozenset):
            walk.append(u)
            continue
        before_cell = suggested[k-1] if k else None
        after_cell = suggested[k+1] if k+1 < len(suggested) else None
        path = paths[u]
        for option in (path, path[::-1]):
            if (before_cell is None or len(before_cell & option[0]) == 3) and (
                    after_cell is None or len(after_cell & option[-1]) == 3):
                walk += option
                break
        else:
            raise AssertionError("bad exterior direction")
    assert all(len(u & v) == 3 for u, v in pairwise(walk))
    assert all(p in walk for p in sum(paths, []))
    assert verify(q, walk) == before
    print(generator.__name__, len(q), "vertices,", len(before[0]), "facets,",
          len(circuits), "cycles on", len(old), "cells, path on", len(walk),
          "cells, six times volume", before[1])


if __name__ == "__main__":
    run(vertical)
    run(alternating)
