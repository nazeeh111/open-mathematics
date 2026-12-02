#!/usr/bin/env python3
"""Exhaustively check three fixed five-direction sets on anchored graph orders."""

import argparse
from functools import cache
from itertools import combinations
from math import lcm
import sys

sys.dont_write_bytecode = True
from search import ZERO, ORIGIN, PENTAGON, add, between, det, diff, extension_graphs, mul


def direction(x, y):
    return (x, 0), (y, 0)


PALETTES = {
    "pentagon": PENTAGON,
    "harmonic": tuple(direction(x, y) for x, y in ((0, 1), (1, 0), (1, 1), (1, -1), (1, 3))),
    "positive": tuple(direction(x, y) for x, y in ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3))),
}


def draw(graph, palette):
    """Find a drawing or exhaust all placements in the given vertex order.

    A new vertex adjacent to both ends of an earlier edge forms a triangle,
    so its lines through those ends are nonparallel. If it has three earlier
    neighbors, it cannot be collinear with all three in a proper drawing,
    since at most two neighbors on one line can be reached without a blocker.
    One pair therefore determines an intersection in the enumerated pencils.
    """
    n = len(graph)
    prior = [[j for j in sorted(graph[i]) if j < i] for i in range(n)]
    assert prior[1] == [0]
    anchors = []
    for i in range(2, n):
        pairs = list(combinations(prior[i], 2))
        edge = next(((a, b) for a, b in pairs if b in graph[a]), None)
        if edge is not None:
            anchors.append([edge])
        else:
            if len(prior[i]) < 3:
                raise ValueError(f"Vertex {i} has no certified pair of pencil anchors")
            anchors.append(list(combinations(prior[i][:3], 2)))

    pairs = []
    for u in palette:
        for v in palette:
            if u == v:
                continue
            a, b = det(u, v)
            norm = a * a + a * b - b * b
            pairs.append((u, v, (a + b, -b), norm))
    denominator = lcm(*(abs(norm) for _, _, _, norm in pairs))

    @cache
    def intersections(p, q):
        result = set()
        delta = diff(q, p)
        for u, v, conjugate, norm in pairs:
            a, b = mul(det(delta, v), conjugate)
            assert a % norm == b % norm == 0
            scale = a // norm, b // norm
            result.add(tuple(add(coordinate, mul(scale, component)) for coordinate, component in zip(p, u)))
        return result - {p, q}

    @cache
    def has_slope(p, q):
        delta = diff(q, p)
        return any(det(delta, d) == ZERO for d in palette)

    visits = [0] * (n + 1)
    positions = [ORIGIN]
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

    # Each extension consumes at most one factor of the common denominator.
    # Scaling the initial edge makes all pencils integral in Z[phi].
    scale = (denominator ** (n - 2), 0)
    for d in palette:
        positions[:] = [ORIGIN, tuple(mul(scale, coordinate) for coordinate in d)]
        drawing = extend()
        if drawing is not None:
            return drawing, visits
    return None, visits


def edges_of(graph):
    return tuple((u, v) for u in sorted(graph) for v in sorted(graph[u]) if u < v)


def near_completions(graph):
    deficient = [v for v in graph if len(graph[v]) < 4]
    deficit = sum(4 - len(graph[v]) for v in deficient)
    if deficit == 2:
        yield graph
        return
    for u, v in combinations(deficient, 2):
        if v in graph[u]:
            continue
        extension = graph.copy()
        extension[u] = graph[u] | {v}
        extension[v] = graph[v] | {u}
        yield from near_completions(extension)


def scan(stop, names):
    remaining = set(names)
    for n, layer in extension_graphs(stop):
        if n < 5:
            continue
        tested = set()
        for graph in layer:
            for candidate in near_completions(graph):
                edges = edges_of(candidate)
                if edges in tested:
                    continue
                tested.add(edges)
                for name in sorted(remaining):
                    drawing, visits = draw(candidate, PALETTES[name])
                    if drawing is None:
                        print(f"{name} obstruction on {n} vertices: {edges}, visits {visits}", flush=True)
                        remaining.remove(name)
                if not remaining:
                    return
        print(f"{n} vertices: checked {len(tested)} labeled candidates", flush=True)


def verify_pentagon_obstruction():
    graph = {v: set() for v in range(7)}
    edges = [(0, 1)] + [(u, v) for u in (0, 1, 5, 6) for v in (2, 3, 4)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    assert [v for v in graph if len(graph[v]) < 4] == [5, 6]
    drawing, visits = draw(graph, PALETTES["pentagon"])
    assert drawing is None
    assert visits == [0, 0, 5, 60, 500, 2580, 1920, 0]
    print(f"Pentagon obstruction has two free ports. Search nodes by depth {visits}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stop", type=int, nargs="?", help="largest graph order to scan")
    parser.add_argument("--palette", choices=PALETTES, action="append")
    parser.add_argument("--witness", action="store_true", help="verify the pentagon obstruction with two free ports")
    args = parser.parse_args()
    if args.witness:
        verify_pentagon_obstruction()
    if args.stop:
        scan(args.stop, args.palette or PALETTES)
