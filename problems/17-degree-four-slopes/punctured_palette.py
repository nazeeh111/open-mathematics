#!/usr/bin/env python3
"""Exact fixed-five-palette checks for punctured degree-four graphs."""
from math import gcd, lcm
from itertools import combinations
import sys

sys.dont_write_bytecode = True
from palette.search import find_drawing as pentagon_drawing


HEXAGON_FIVE = ((0, 1), (1, 0), (1, 1), (1, -1), (1, -3))
COLLINEAR_FIVE = ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3))


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def between(p, q, r):
    delta = sub(q, p)
    axis = 0 if delta[0] else 1
    return min(p[axis], q[axis]) < r[axis] < max(p[axis], q[axis]) and det(delta, sub(r, p)) == 0


def rational_drawings(graph, order, directions):
    """Enumerate proper fixed-palette drawings after normalizing one edge."""
    earlier = [[j for j in range(i) if order[j] in graph[v]] for i, v in enumerate(order)]
    assert 0 in earlier[1]
    anchors = []
    for prior in earlier[2:]:
        adjacent_pair = next(((a, b) for a, b in combinations(prior, 2)
                              if order[a] in graph[order[b]]), None)
        assert adjacent_pair or len(prior) >= 3
        anchors.append([adjacent_pair] if adjacent_pair else list(combinations(prior[:3], 2)))
    line_pairs = [(u, v, det(u, v)) for u in directions for v in directions if u != v]
    edges = [(j, i) for i, prior in enumerate(earlier) for j in prior]
    scale = lcm(*(abs(d) for _, _, d in line_pairs)) ** (len(order) - 2)

    def intersections(p, q):
        delta = sub(q, p)
        for u, v, denominator in line_pairs:
            multiplier, remainder = divmod(det(delta, v), denominator)
            assert remainder == 0
            yield p[0] + multiplier * u[0], p[1] + multiplier * u[1]

    def extend(points):
        k = len(points)
        if k == len(order):
            yield dict(zip(order, points))
            return
        candidates = {p for a, b in anchors[k - 2] for p in intersections(points[a], points[b])}
        for p in sorted(candidates):
            if p in points:
                continue
            if any(not any(det(sub(p, points[j]), d) == 0 for d in directions) for j in earlier[k]):
                continue
            if any(between(points[a], points[b], p) for a, b in edges if b < k):
                continue
            if any(between(p, points[a], points[b]) for a in earlier[k] for b in range(k) if a != b):
                continue
            yield from extend((*points, p))

    for seed in directions:
        yield from extend(((0, 0), (scale * seed[0], scale * seed[1])))


def graph_from_edges(order, edges):
    graph = {i: set() for i in range(order)}
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def puncture():
    sides = (0, 1, 5, 6)
    middle = (2, 3, 4)
    return graph_from_edges(7, [(0, 1), *((u, v) for u in sides for v in middle)])


def punctured_clique():
    return graph_from_edges(5, [e for e in combinations(range(5), 2) if e != (3, 4)])


def verify_ports():
    graph = punctured_clique()
    for name, palette in (("hexagon", HEXAGON_FIVE), ("collinear", COLLINEAR_FIVE)):
        classes = {True: 0, False: 0}
        for points in rational_drawings(graph, range(5), palette):
            direction = sub(points[4], points[3])
            blocked = any(between(points[3], points[4], points[i]) for i in range(3))
            in_palette = any(det(direction, allowed) == 0 for allowed in palette)
            assert blocked == in_palette
            classes[blocked] += 1
        assert classes == {True: 12, False: 24}
        print(f"Punctured K5, {name}: 24 legal missing segments and 12 blocked")


def verify_join():
    first = ((0, 0), (0, 1), (-1, -1), (-1, -2), (-1, 0))
    second = ((-111, -110), (-111, -146), (-75, -38), (-75, -74),
              (-75, -110), (-39, -2), (-39, -38))
    points = first + second
    edges = [(u, v) for u, adj in punctured_clique().items() for v in adj if u < v]
    edges += [(u + 5, v + 5) for u, adj in puncture().items() for v in adj if u < v]
    edges += [(3, 10), (4, 11)]
    assert len(set(points)) == 12 and len(edges) == 24
    for u, v in edges:
        p, q = points[u], points[v]
        assert any(det(sub(p, q), d) == 0 for d in COLLINEAR_FIVE)
        assert all(not between(p, q, r) for w, r in enumerate(points) if w not in (u, v))
    print("Joined punctured K5 and H: proper 12-vertex, 24-edge rational-palette drawing")


def main():
    graph = puncture()
    result, counts = pentagon_drawing(graph, range(7))
    assert result is None
    print(f"Punctured H, pentagon: 0 drawings; visits {counts}")
    for name, palette in (("hexagon", HEXAGON_FIVE), ("collinear", COLLINEAR_FIVE)):
        drawings = list(rational_drawings(graph, range(7), palette))
        assert len(drawings) == 864
        sample = drawings[0]
        divisor = gcd(*(c for point in sample.values() for c in point))
        coordinates = tuple(tuple(c // divisor for c in point) for point in sample.values())
        print(f"Punctured H, {name}: {len(drawings)} normalized drawings, sample {coordinates}")
    verify_ports()
    verify_join()


if __name__ == "__main__":
    main()
