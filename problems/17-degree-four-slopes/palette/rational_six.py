#!/usr/bin/env python3
"""Exact tests for the fixed palette with slopes ∞, 0, ±1 and ±3.

The graph class admits an order starting with an edge, with every later
vertex adjacent to two adjacent earlier vertices or three earlier vertices.
The four-regular completions through order 18 are all drawable.
"""
import argparse
from functools import cache
from itertools import combinations
from math import lcm
import sys

sys.dont_write_bytecode = True
from search import extension_graphs, regular_completions

DIRECTIONS = ((0, 1), (1, 0), (1, 1), (1, -1), (1, 3), (1, -3))


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def diff(u, v):
    return u[0] - v[0], u[1] - v[1]


PAIRS = tuple((u, v, det(u, v)) for u in DIRECTIONS for v in DIRECTIONS if u != v)
DENOMINATOR = lcm(*(abs(d) for _, _, d in PAIRS))


@cache
def intersections(p, q):
    result = set()
    delta = diff(q, p)
    for u, v, denominator in PAIRS:
        numerator = det(delta, v)
        scale, remainder = divmod(numerator, denominator)
        assert remainder == 0
        result.add((p[0] + scale * u[0], p[1] + scale * u[1]))
    return result - {p, q}


def has_slope(p, q):
    x, y = diff(p, q)
    return x == 0 or y == 0 or abs(y) in (abs(x), 3 * abs(x))


def between(p, q, r):
    delta = diff(q, p)
    if det(delta, diff(r, p)) != 0:
        return False
    i = 0 if delta[0] else 1
    return min(p[i], q[i]) < r[i] < max(p[i], q[i])


def find_drawing(graph):
    n = len(graph)
    prior = [[j for j in sorted(graph[i]) if j < i] for i in range(n)]
    anchors = []
    for i in range(2, n):
        pairs = list(combinations(prior[i], 2))
        edge = next(((a, b) for a, b in pairs if b in graph[a]), None)
        if edge is not None:
            anchors.append([edge])
        else:
            assert len(prior[i]) >= 3
            anchors.append(list(combinations(prior[i][:3], 2)))

    # Every extension introduces at most one factor of DENOMINATOR
    # in coordinate denominators. A common initial scaling keeps
    # all subsequent intersection calculations integral.
    scale = DENOMINATOR ** (n - 2)
    visits = [0] * (n + 1)
    positions = [(0, 0)]
    edges = [(a, b) for b in range(n) for a in prior[b]]

    def extend():
        k = len(positions)
        visits[k] += 1
        if k == n:
            return tuple(positions)
        candidates = {p for a, b in anchors[k - 2] for p in intersections(positions[a], positions[b])}
        for p in sorted(candidates):
            if p in positions or any(not has_slope(p, positions[j]) for j in prior[k]):
                continue
            if any(between(positions[a], positions[b], p) for a, b in edges if b < k):
                continue
            if any(between(p, positions[a], q) for a in prior[k] for j, q in enumerate(positions) if a != j):
                continue
            positions.append(p)
            drawing = extend()
            if drawing is not None:
                return drawing
            positions.pop()
        return None

    for x, y in DIRECTIONS:
        positions[:] = [(0, 0), (scale * x, scale * y)]
        drawing = extend()
        if drawing is not None:
            return drawing, visits
    return None, visits


def check_witness():
    """Verify the rational drawing of K4,3 plus a matching in the large part."""
    points = ((0, 0), (0, 6), (-6, 0), (-6, 6), (-1, 3), (-3, -3), (-3, 9))
    edges = [(0, 1), (5, 6)]
    edges += [(u, v) for u in (0, 1, 5, 6) for v in (2, 3, 4)]
    assert len(set(points)) == len(points)
    for u, v in edges:
        assert has_slope(points[u], points[v])
        assert all(not between(points[u], points[v], p)
                   for k, p in enumerate(points) if k not in (u, v))
    print("Seven-vertex witness verified.")


def scan(stop):
    for n, layer in extension_graphs(stop):
        tested = set()
        for graph in layer:
            for completion in regular_completions(graph):
                edges = tuple((u, v) for u in sorted(completion)
                              for v in sorted(completion[u]) if u < v)
                if edges in tested:
                    continue
                tested.add(edges)
                drawing, visits = find_drawing(completion)
                if drawing is None:
                    print(f"Obstruction on {n} vertices, edges {edges}, visits {visits}", flush=True)
                    return
        print(f"{n} vertices: {len(layer)} extension graphs, {len(tested)} labelled completions", flush=True)
        intersections.cache_clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stop", type=int, nargs="?", help="largest graph order to scan")
    parser.add_argument("--witness", action="store_true", help="verify the seven-vertex drawing")
    args = parser.parse_args()
    if args.witness:
        check_witness()
    if args.stop:
        scan(args.stop)
