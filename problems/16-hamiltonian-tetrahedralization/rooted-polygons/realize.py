"""Rational realizations of prescribed rooted polygons.

Call realize(faces, order) on an abstract triangulated sphere. The face list
uses sites 0, ..., n-1. The order lists face indices starting at the opening.
This creates a new realization. It does not move sites in a given input.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm


@dataclass(frozen=True)
class Realization:
    vertices: tuple
    apex: tuple
    projected: tuple
    limit: tuple
    heights: tuple
    epsilon: Fraction
    tau: Fraction


def edges(t):
    return combinations(sorted(t), 2)


def connected(graph):
    start = next(iter(graph))
    seen = {start}
    todo = [start]
    for v in todo:
        todo.extend(graph[v] - seen)
        seen.update(graph[v])
    return len(seen) == len(graph)


def sphere(triangles):
    """Validate a closed connected triangulated surface of Euler characteristic 2."""
    sites = set().union(*triangles)
    n = len(sites)
    if n < 4 or sites != set(range(n)):
        raise ValueError("Use contiguous site labels starting at zero.")
    if len(set(triangles)) != 2*n-4 or len(triangles) != 2*n-4:
        raise ValueError("Need 2n-4 distinct triangles.")
    neighbors = {v: set() for v in sites}
    links = [{} for _ in sites]
    on_edge = {}
    for i, t in enumerate(triangles):
        if len(t) != 3:
            raise ValueError("Each face must have three sites.")
        for a, b in edges(t):
            c, = t - {a, b}
            neighbors[a].add(b)
            neighbors[b].add(a)
            links[c].setdefault(a, set()).add(b)
            links[c].setdefault(b, set()).add(a)
            on_edge.setdefault((a, b), []).append(i)
    if not connected(neighbors) or not all(connected(link) for link in links):
        raise ValueError("Disconnected sphere or vertex link.")
    if not all(len(incident) == 2 for incident in on_edge.values()):
        raise ValueError("Each edge must be in exactly two faces.")
    return neighbors, on_edge


def grow(triangles, order, on_edge):
    if not order or any(i not in range(len(triangles)) for i in order):
        raise ValueError("Give at least one valid face index.")
    rim = triangles[order[0]]
    # Each current boundary edge remembers its original rim side and depth.
    boundary = {e: (e, 0) for e in edges(rim)}
    branches = {e: {e} for e in boundary}
    q = dict(zip(sorted(rim), [(0, 0), (1, 0), (0, 1)]))
    insertions = {}
    for i in order[1:]:
        face = triangles[i]
        new = face - q.keys()
        if len(new) != 1:
            raise ValueError("An insertion requires one fresh site.")
        x, = new
        edge = tuple(sorted(face - new))
        if edge not in boundary:
            raise ValueError("Attach along the current boundary.")
        root, parent_depth = boundary.pop(edge)
        a, b = edge
        q[x] = tuple(Fraction(s+t, 2) for s, t in zip(q[a], q[b]))
        corner, = rim - set(root)
        insertions[x] = (corner, parent_depth+1)
        for v in (a, b):
            child = tuple(sorted((v, x)))
            boundary[child] = root, parent_depth+1
            branches[root].add(child)
    for branch in branches.values():
        sites = set().union(*branch)
        if any(a in sites and b in sites and (a, b) not in branch for a, b in on_edge):
            raise ValueError("A branch is not induced.")
    return q, insertions


def harmonic(q, neighbors):
    """Solve the two grounded Laplacian systems together, over the rationals."""
    interior = sorted(neighbors.keys() - q.keys())
    matrix = []
    for i in interior:
        row = [len(neighbors[i]) if i == j else -int(j in neighbors[i])
               for j in interior]
        row += [sum(q[j][k] for j in neighbors[i] if j in q) for k in (0, 1)]
        matrix.append(list(map(Fraction, row)))
    # The grounded Laplacian is positive definite, so its pivots are nonzero.
    for k, row in enumerate(matrix):
        pivot = row[k]
        row[:] = [x / pivot for x in row]
        for j, other in enumerate(matrix):
            if j != k and other[k]:
                other[:] = [x-other[k]*y for x, y in zip(other, row)]
    for i, row in zip(interior, matrix):
        q[i] = tuple(row[-2:])


def cap(points, rim, disk, triangles, on_edge):
    """Integrate the affine increments, storing planes by their values at sites."""
    def area(a, b, j):
        x, y = points[a]
        u, v = points[b]
        s, t = points[j]
        return (u-x)*(t-y) - (v-y)*(s-x)

    queue = [min(disk)]
    planes = {queue[0]: [0] * len(points)}
    for i in queue:
        for a, b in edges(triangles[i]):
            neighbor, = set(on_edge[a, b]) - {i}
            if neighbor not in disk:
                continue
            c, = triangles[i] - {a, b}
            if area(a, b, c) < 0:
                a, b = b, a
            plane = [h + area(a, b, j) for j, h in enumerate(planes[i])]
            if neighbor in planes:
                if planes[neighbor] != plane:
                    raise ArithmeticError("Inconsistent plane increments.")
            else:
                planes[neighbor] = plane
                queue.append(neighbor)
    if planes.keys() != disk:
        raise ArithmeticError("Complementary disk disconnected.")
    g = tuple(map(min, zip(*planes.values())))
    ga, gb, gc = (g[i] for i in sorted(rim))
    return tuple(h - ((1-x-y)*ga + x*gb + y*gc) for h, (x, y) in zip(g, points))


def parameter(base, directions, heights):
    """Use a common upper bound on the coefficient sums of all determinant tests."""
    scale = lcm(*(Fraction(x).denominator for pts in (base, directions) for q in pts for x in q))
    height_scale = lcm(*(Fraction(h).denominator for h in heights))
    k = max(int(scale * (abs(x) + abs(y))) for q, d in zip(base, directions)
            for x, y in zip(q, d))
    h = max(1, max(int(height_scale * abs(v)) for v in heights))
    bound = 24*k*k*h
    return Fraction(1, 1 << (bound+1).bit_length())


def realize(faces, order):
    """Construct Q and the stacked point. Use the rim labels in increasing order."""
    triples = tuple(tuple(t) for t in faces)
    if any(len(t) != 3 for t in triples):
        raise ValueError("Need triangular faces.")
    triangles = tuple(map(frozenset, triples))
    order = tuple(order)
    neighbors, on_edge = sphere(triangles)
    q, insertions = grow(triangles, order, on_edge)
    rim = triangles[order[0]]
    disk = set(range(len(triangles))) - set(order)
    harmonic(q, neighbors)
    limit = tuple(q[i] for i in range(len(q)))
    heights = cap(limit, rim, disk, triangles, on_edge)

    highest = max((d for c, d in insertions.values()), default=0)
    directions = [(0, 0)] * len(limit)
    for i, (c, d) in insertions.items():
        directions[i] = tuple(b-a for a, b in zip(limit[i], limit[c]))
    eps = parameter(limit, directions, heights)
    moved = list(limit)
    for i, (c, d) in insertions.items():
        scale = eps ** (highest+1-d)
        moved[i] = tuple(a + scale*v for a, v in zip(limit[i], directions[i]))

    directions = [(0, 0)] * len(limit)
    for j, i in enumerate(sorted(neighbors.keys() - rim), 1):
        directions[i] = j, j*j
    tau = parameter(moved, directions, heights)
    projected = tuple(tuple(a + tau*v for a, v in zip(qi, di))
                      for qi, di in zip(moved, directions))
    m = 1 + max(heights)
    vertices = tuple(tuple(Fraction(m*v, m-h) for v in (*qi, h))
                     for qi, h in zip(projected, heights))
    return Realization(vertices, (0, 0, -m), projected, limit, heights, eps, tau)
