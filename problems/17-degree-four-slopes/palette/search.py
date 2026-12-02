#!/usr/bin/env python3
"""Exhaustive pentagon-palette tests for graphs with suitable vertex orders."""

from collections import Counter
from functools import cache
from itertools import combinations
import argparse

# Store a + b*phi as (a,b), where phi^2 = phi + 1.
ZERO = (0, 0)
ONE = (1, 0)
PHI = (0, 1)
PENTAGON = (
    (ONE, ZERO),
    (ZERO, ONE),
    ((-1, 0), PHI),
    ((0, -1), PHI),
    ((0, -1), ONE),
)
ORIGIN = (ZERO, ZERO)
SEED = (ONE, ZERO)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1]


def sign(a):
    rational, radical = 2 * a[0] + a[1], a[1]
    if rational >= 0 and radical >= 0:
        return int(rational != 0 or radical != 0)
    if rational <= 0 and radical <= 0:
        return -1
    if rational * rational > 5 * radical * radical:
        return 1 if rational > 0 else -1
    return 1 if radical > 0 else -1


def diff(a, b):
    return sub(a[0], b[0]), sub(a[1], b[1])


def det(a, b):
    return sub(mul(a[0], b[1]), mul(a[1], b[0]))


def unit_inverse(value):
    a, b = value
    norm = a * a + a * b - b * b
    assert abs(norm) == 1
    return norm * (a + b), -norm * b


LINE_PAIRS = [
    (d, e, unit_inverse(det(d, e)))
    for d in PENTAGON for e in PENTAGON if d != e
]


@cache
def intersections(p, q):
    delta = diff(q, p)
    points = set()
    for d, e, inverse in LINE_PAIRS:
        scale = mul(det(delta, e), inverse)
        points.add((add(p[0], mul(scale, d[0])), add(p[1], mul(scale, d[1]))))
    return sorted(points - {p, q})


@cache
def has_palette_slope(p, q):
    displacement = diff(p, q)
    return any(det(displacement, direction) == ZERO for direction in PENTAGON)


def between(p, q, r):
    displacement = diff(q, p)
    if det(displacement, diff(r, p)) != ZERO:
        return False
    axis = 0 if displacement[0] != ZERO else 1
    return sign(sub(r[axis], p[axis])) * sign(sub(r[axis], q[axis])) < 0


def find_drawing(neighbors, order):
    n = len(order)
    assert n >= 2 and order[1] in neighbors[order[0]]
    assert len(set(order)) == len(neighbors) == n
    positions = [ORIGIN, SEED]
    earlier = [[i for i in range(k) if order[i] in neighbors[v]] for k, v in enumerate(order)]
    anchors = []
    for k in range(2, n):
        pairs = list(combinations(earlier[k], 2))
        adjacent_pair = next(((i, j) for i, j in pairs if order[j] in neighbors[order[i]]), None)
        if adjacent_pair is not None:
            anchors.append([adjacent_pair])
        elif len(earlier[k]) >= 3:
            anchors.append(list(combinations(earlier[k][:3], 2)))
        else:
            raise ValueError("Each extension needs an adjacent anchor pair or at least three anchors")
    prior_edges = [(i, j) for j in range(1, n) for i in earlier[j]]
    visits = [0] * (n + 1)

    def extend():
        k = len(positions)
        visits[k] += 1
        if k == n:
            return tuple(positions)
        candidates = {p for a, b in anchors[k - 2] for p in intersections(positions[a], positions[b])}
        for p in sorted(candidates):
            if p in positions:
                continue
            if any(not has_palette_slope(p, positions[j]) for j in earlier[k]):
                continue
            if any(between(positions[i], positions[j], p) for i, j in prior_edges if j < k):
                continue
            if any(between(p, positions[i], positions[j]) for i in earlier[k] for j in range(k) if j != i):
                continue
            positions.append(p)
            result = extend()
            if result is not None:
                return result
            positions.pop()
        return None

    return extend(), visits


def cycle_square(n):
    assert n >= 5
    return {v: {(v + step) % n for step in (-2, -1, 1, 2)} for v in range(n)}


def degree_signature(graph, v):
    return len(graph[v]), tuple(sorted(len(graph[w]) for w in graph[v]))


def extension_graphs(stop):
    layer = [{0: {1}, 1: {0}}]
    for n in range(2, stop + 1):
        yield n, layer
        following = {}
        for graph in layer:
            available = [u for u in graph if len(graph[u]) < 4]
            anchor_sets = [
                pair for pair in combinations(available, 2) if pair[0] in graph[pair[1]]
            ]
            anchor_sets += list(combinations(available, 3))
            anchor_sets += list(combinations(available, 4))
            for anchors in anchor_sets:
                extension = {w: set(adjacent) for w, adjacent in graph.items()}
                extension[n] = set(anchors)
                for u in anchors:
                    extension[u].add(n)
                signature = tuple(sorted(degree_signature(extension, v) for v in extension))
                bucket = following.setdefault(signature, [])
                if not any(isomorphic(extension, old) for old in bucket):
                    bucket.append(extension)
        layer = [graph for bucket in following.values() for graph in bucket]


def isomorphic(left, right):
    """Exact backtracking isomorphism check inside a degree-signature bucket."""
    signatures = {v: degree_signature(right, v) for v in right}
    choices = {v: [w for w in right if signatures[w] == degree_signature(left, v)] for v in left}
    order = sorted(left, key=lambda v: len(choices[v]))
    matching = {}

    def extend():
        if len(matching) == len(left):
            return True
        v = order[len(matching)]
        for w in choices[v]:
            if w in matching.values():
                continue
            if all((anchor in left[v]) == (image in right[w]) for anchor, image in matching.items()):
                matching[v] = w
                if extend():
                    return True
                del matching[v]
        return False

    return extend()


def regular_completions(graph):
    deficient = [v for v in graph if len(graph[v]) < 4]
    if not deficient:
        yield graph
        return
    u = deficient[0]
    for v in deficient[1:]:
        if v in graph[u]:
            continue
        extension = {w: set(neighbors) for w, neighbors in graph.items()}
        extension[u].add(v)
        extension[v].add(u)
        yield from regular_completions(extension)


def scan(stop):
    for n, layer in extension_graphs(stop):
        tested = set()
        for tree in layer:
            for graph in regular_completions(tree):
                edges = tuple((u, v) for u in graph for v in sorted(graph[u]) if u < v)
                if edges in tested:
                    continue
                tested.add(edges)
                drawing, visits = find_drawing(graph, range(n))
                if drawing is None:
                    print(f"Obstruction on {n} vertices, edges {edges}, visits {visits}", flush=True)
                    return
        print(f"{n} vertices: {len(layer)} extension graphs, {len(tested)} labelled completions", flush=True)
        intersections.cache_clear()
        has_palette_slope.cache_clear()


def count_unordered_witness_candidates():
    seed = ORIGIN, SEED
    counts = Counter()
    for triple in combinations(intersections(*seed), 3):
        initial = (*seed, *triple)
        edges = [seed, *((a, b) for a in seed for b in triple)]
        if any(between(a, b, p) for a, b in edges for p in initial if p not in (a, b)):
            continue
        candidates = {p for a, b in combinations(triple, 2) for p in intersections(a, b)}
        legal = [
            p for p in candidates
            if p not in initial
            and all(has_palette_slope(p, q) for q in triple)
            and all(not between(a, b, p) for a, b in edges)
            and all(not between(p, q, r) for q in triple for r in initial if r != q)
        ]
        counts[len(legal)] += 1
        for p, q in combinations(legal, 2):
            if has_palette_slope(p, q) and all(not between(p, q, r) for r in initial):
                blocked = sum(between(p, r, q) + between(q, r, p) for r in triple)
                assert blocked > 0
                counts[f"pair with {blocked} blocked edges"] += 1
    return counts


def check_witness():
    """Check the lower and upper certificates for the seven-vertex component."""
    sides = (0, 1, 5, 6)
    middle = (2, 3, 4)
    graph = {v: set(sides) for v in middle}
    for u, v in ((0, 1), (5, 6)):
        graph[u] = set(middle) | {v}
        graph[v] = set(middle) | {u}

    drawing, visits = find_drawing(graph, range(7))
    assert drawing is None
    assert visits == [0, 0, 1, 12, 100, 516, 384, 0]
    print(f"Pentagon palette exhausted. Search nodes by depth {visits}.")
    counts = count_unordered_witness_candidates()
    assert counts == {0: 40, 1: 28, 2: 18, "pair with 1 blocked edges": 16,
                      "pair with 2 blocked edges": 2}
    print(f"Unordered triples and pair checks {dict(counts)}.")


    points = (
        (ZERO, ZERO),
        (ONE, ZERO),
        ((-1, 1), (-2, 1)),
        ((-1, 1), (-1, 1)),
        ((0, -1), (0, 1)),
        ((-2, 0), (-1, 2)),
        ((-1, 0), (-1, 2)),
    )
    clique = (
        (ZERO, ZERO),
        (ONE, ZERO),
        ((0, -1), (1, 1)),
        ((0, -1), PHI),
        (ZERO, PHI),
    )
    clique_vertices = set(range(7, 12))
    graph.update({v: clique_vertices - {v} for v in clique_vertices})
    points += tuple((add(x, (5, 0)), y) for x, y in clique)
    palette = PENTAGON + ((ONE, ONE),)
    assert len(set(points)) == len(graph)
    used = set()
    for u in graph:
        for v in graph[u]:
            direction, = (d for d in palette if det(diff(points[u], points[v]), d) == ZERO)
            used.add(direction)
            assert all(not between(points[u], points[v], p)
                       for w, p in enumerate(points) if w not in (u, v))
    assert used == set(palette)
    print("Six-slope witness for the disjoint union verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="*", help="orders of cycle squares to test")
    parser.add_argument("--scan", type=int, help="scan 4-regular completions of extension graphs up to this order")
    parser.add_argument("--witness", action="store_true", help="check both certificates for the obstruction")
    args = parser.parse_args()
    if args.witness:
        check_witness()
    if args.scan:
        scan(args.scan)
    for n in args.orders:
        drawing, visits = find_drawing(cycle_square(n), range(n))
        print(f"C_{n}^2: {'drawable' if drawing is not None else 'obstruction'}, visits {visits}", flush=True)
        if drawing is not None:
            print(drawing, flush=True)


if __name__ == "__main__":
    main()
