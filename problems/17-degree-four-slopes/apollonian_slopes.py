#!/usr/bin/env python3
"""Exact finite Apollonian matrix Cayley graphs and four-slope drawings."""
import argparse
from collections import Counter, deque
from math import isqrt


DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, -1))
IDENTITY = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def images(matrix, prime):
    totals = tuple(map(sum, zip(*matrix)))
    for i, row in enumerate(matrix):
        replacement = tuple((2 * total - 3 * entry) % prime for total, entry in zip(totals, row))
        yield matrix[:i] + (replacement,) + matrix[i + 1:]


def cayley_graph(prime):
    if prime < 3 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        raise ValueError("The modulus must be an odd prime")
    matrices = [IDENTITY]
    index = {IDENTITY: 0}
    adjacency = []
    for matrix in matrices:
        neighbors = []
        for adjacent in images(matrix, prime):
            if adjacent not in index:
                index[adjacent] = len(matrices)
                matrices.append(adjacent)
            neighbors.append(index[adjacent])
        adjacency.append(tuple(neighbors))
    return matrices, adjacency


def verify_gram(matrices, prime):
    for matrix in matrices:
        sums = tuple(map(sum, matrix))
        for i, row in enumerate(matrix):
            for j in range(i, 4):
                value = 2 * sum(a * b for a, b in zip(row, matrix[j])) - sums[i] * sums[j]
                assert value % prime == (1 if i == j else prime - 1)


def verify_fibers(matrices, adjacency):
    for vertex, neighbors in enumerate(adjacency):
        assert len(set(neighbors)) == 4 and vertex not in neighbors
        assert all(adjacency[neighbor][i] == vertex for i, neighbor in enumerate(neighbors))
    for i in range(4):
        fibers = Counter(matrix[:i] + matrix[i + 1:] for matrix in matrices)
        assert set(fibers.values()) == {2}
    return len(matrices) // 2


def girth(adjacency):
    """A root suffices by right-multiplication transitivity of the left Cayley graph."""
    distances = {0: 0}
    parents = {0: None}
    queue = deque([0])
    shortest = None
    while queue:
        u = queue.popleft()
        if shortest is not None and 2 * distances[u] >= shortest:
            continue
        for v in adjacency[u]:
            if v not in distances:
                distances[v] = distances[u] + 1
                parents[v] = u
                queue.append(v)
            elif v != parents[u]:
                cycle = distances[u] + distances[v] + 1
                if shortest is None or cycle < shortest:
                    shortest = cycle
    return shortest


def radix_weights(matrices):
    tags = [(i, row) for i in range(4) for row in sorted({matrix[i] for matrix in matrices})]
    return {tag: 4**exponent for exponent, tag in enumerate(tags)}


def draw(matrices):
    """Sum distinct powers of four in the preset direction for each row tag."""
    weights = radix_weights(matrices)
    points = []
    for matrix in matrices:
        x = y = 0
        for i, row in enumerate(matrix):
            weight = weights[i, row]
            dx, dy = DIRECTIONS[i]
            x += weight * dx
            y += weight * dy
        points.append((x, y))
    return points, len(weights)


def normal(point, direction):
    return direction[0] * point[1] - direction[1] * point[0]


def verify_drawing(matrices, adjacency):
    points, tags = draw(matrices)
    assert len(set(points)) == len(matrices)
    for i, direction in enumerate(DIRECTIONS):
        values = [normal(point, direction) for point in points]
        line_sizes = Counter(values)
        assert set(line_sizes.values()) == {2}
        assert all(values[u] == values[neighbors[i]] for u, neighbors in enumerate(adjacency))
    return tags


def replay(prime, exact_projection):
    matrices, adjacency = cayley_graph(prime)
    verify_gram(matrices, prime)
    fiber_count = verify_fibers(matrices, adjacency)
    result = f"p={prime}: {len(matrices)} vertices, {2 * len(matrices)} edges, "
    result += f"girth {girth(adjacency)}, {fiber_count} size-two fibers per coordinate"
    if exact_projection:
        tags = verify_drawing(matrices, adjacency)
        result += f", 4 slopes with {tags} radix tags"
    print(result, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="*", type=int, default=[3, 5])
    parser.add_argument("--project", action="store_true", help="compute full radix coordinates for all moduli")
    args = parser.parse_args()
    for prime in args.primes:
        replay(prime, args.project or prime <= 5)
