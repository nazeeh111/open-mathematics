#!/usr/bin/env python3
"""An exact chain of diamond blocks with jointly rigid boundary readouts."""
from fractions import Fraction
from itertools import combinations


DIAMOND = ((5, -4), (-5, -1), (-2, -2), (-3, -4))
OFFSET = (5, 6)
STEP = (50, 7)
DIAMOND_EDGES = tuple(pair for pair in combinations(range(4), 2) if pair != (0, 1))
CONNECTORS = ((0, 1), (1, 2), (2, 3))
READOUT = 8
BLOCK_SIZE = 12


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def subtract(a, b):
    return a[0] - b[0], a[1] - b[1]


def scale(a, factor):
    return a[0] * factor, a[1] * factor


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def block():
    points = DIAMOND + tuple(scale(u, 2) for u in DIAMOND) + tuple(add(u, OFFSET) for u in DIAMOND)
    edges = DIAMOND_EDGES + tuple((u + 4, v + 4) for u, v in DIAMOND_EDGES)
    edges += ((0, 4), (1, 5))
    edges += tuple((base + i, READOUT + i) for i in range(4) for base in (0, 4))
    return points, edges


def chain(length):
    """Return integer vertex positions and undirected edges for length blocks."""
    if length < 1:
        raise ValueError("A chain must contain at least one block")
    positions, local_edges = block()
    points = tuple(add(p, scale(STEP, k)) for k in range(length) for p in positions)
    edges = [(BLOCK_SIZE * k + u, BLOCK_SIZE * k + v)
             for k in range(length) for u, v in local_edges]
    edges += [(BLOCK_SIZE * k + READOUT + i, BLOCK_SIZE * (k + 1) + READOUT + j)
              for k in range(length - 1) for i, j in CONNECTORS]
    return points, edges


def proper(points, edges):
    if len(set(points)) != len(points):
        return False
    for u, v in edges:
        p, q = points[u], points[v]
        motion = subtract(q, p)
        axis = 0 if motion[0] else 1
        lower, upper = sorted((p[axis], q[axis]))
        for w, r in enumerate(points):
            if w not in (u, v) and lower < r[axis] < upper and det(motion, subtract(r, p)) == 0:
                return False
    return True


def determinant3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def rank(rows):
    """Exact row rank by sparse elimination in increasing pivot order."""
    pivots = {}
    for row in rows:
        row = {i: Fraction(value) for i, value in row.items() if value}
        while row:
            j = min(row)
            coefficient = row[j]
            if j not in pivots:
                pivots[j] = {i: value / coefficient for i, value in row.items()}
                break
            for i, value in pivots[j].items():
                next_value = row.get(i, 0) - coefficient * value
                if next_value:
                    row[i] = next_value
                else:
                    row.pop(i, None)
    return len(pivots)


def verify(length):
    points, edges = chain(length)
    assert proper(points, edges)
    assert len(edges) == 23 * length - 3
    degrees = [0] * len(points)
    rows = []
    for u, v in edges:
        dx, dy = subtract(points[v], points[u])
        rows.append({2*u: -dy, 2*u+1: dx, 2*v: dy, 2*v+1: -dx})
        degrees[u] += 1
        degrees[v] += 1
    assert max(degrees) == 4
    assert sum(4 - degree for degree in degrees) == 2 * length + 6
    for k in range(1, length - 1):
        assert degrees[BLOCK_SIZE*k + READOUT:BLOCK_SIZE*(k+1)] == [3, 4, 4, 3]
    pinned = [{2*v + axis: 1} for v in range(len(points)) if v % BLOCK_SIZE >= READOUT for axis in (0, 1)]
    assert rank(rows) == len(edges)
    assert rank(rows + pinned) == 2 * len(points) - length
    print(f"{length} blocks: {len(points)} vertices, {len(edges)} edges, "
          f"{2 * length + 6} spare stubs, boundary motion dimension 3")


def verify_added_matching(count):
    """Use spaced blocks so an exact congruence excludes all third vertices."""
    local, edges = block()
    start, end = local[READOUT], local[READOUT + 3]
    chord = subtract(end, start)
    period = abs(det(STEP, chord))
    assert period == 56
    assert all(det(chord, subtract(w, start)) % period
               for w in local if w not in (start, end))
    points, _ = chain((count - 1) * period + 1)
    added = []
    directions = []
    for i in range(count):
        j = count - 1 - i
        u = BLOCK_SIZE * (i * period) + READOUT
        v = BLOCK_SIZE * (j * period) + READOUT + 3
        added.append((u, v))
        directions.append(subtract(points[v], points[u]))
    assert len({w for e in added for w in e}) == 2 * count
    assert all(det(a, b) for a, b in combinations(directions, 2))
    assert proper(points, added)
    internal_matching = ((0, 2), (1, 3), (4, 7), (5, 9), (6, 10))
    assert set(internal_matching) <= set(edges)
    covered = [v for e in internal_matching for v in e]
    assert sorted(covered) == [v for v in range(BLOCK_SIZE) if v not in (READOUT, READOUT + 3)]
    print(f"{count} added matching edges, {count} different directions, no blockers")


def main():
    points, _ = block()
    assert det(DIAMOND[0], DIAMOND[1])
    assert all(det(point, OFFSET) for point in DIAMOND)
    assert all(det(subtract(DIAMOND[i], DIAMOND[2]), subtract(DIAMOND[3], DIAMOND[2])) for i in (0, 1))
    assert max(p[0] for p in points) - min(p[0] for p in points) < STEP[0]
    rows = []
    for i, j in CONNECTORS:
        p, q = points[READOUT+i], points[READOUT+j]
        motion = subtract(add(q, STEP), p)
        rows.append((motion[1], -motion[0], det(q, motion)))
    assert determinant3(rows) == -24940
    for length in (1, 2, 4):
        verify(length)
    verify_added_matching(5)


if __name__ == "__main__":
    main()
