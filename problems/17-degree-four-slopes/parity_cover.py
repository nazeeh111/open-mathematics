#!/usr/bin/env python3
"""Exact four-slope drawings of parity covers of bipartite quartic graphs."""
from collections import Counter, deque
from itertools import product


DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, -1))


def base_graph(order, edges, root):
    if not 0 <= root < order:
        raise ValueError("The root must be a vertex in 0..order-1")
    edges = tuple(sorted(tuple(sorted(edge)) for edge in edges))
    if len(set(edges)) != len(edges):
        raise ValueError("Parallel edges are unsupported")
    neighbors = [set() for _ in range(order)]
    for u, v in edges:
        if not 0 <= u < v < order:
            raise ValueError("Edges need distinct endpoints in 0..order-1")
        neighbors[u].add(v)
        neighbors[v].add(u)
    if max(map(len, neighbors)) > 4:
        raise ValueError("The maximum degree must be at most four")
    sides = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in sorted(neighbors[u]):
            if v not in sides:
                sides[v] = 1 - sides[u]
                queue.append(v)
            elif sides[u] == sides[v]:
                raise ValueError("The base graph must be bipartite")
    if len(sides) != order:
        raise ValueError("The base graph must be connected")
    return edges, neighbors, sides


def edge_colors(neighbors, sides):
    """Pad to a regular bipartite multigraph and remove perfect matchings."""
    original = {(u, v) for u in sides if sides[u] == 0 for v in neighbors[u]}
    degree = max(map(len, neighbors))
    left = sorted(u for u in sides if sides[u] == 0)
    right = sorted(v for v in sides if sides[v] == 1)
    size = max(len(left), len(right))
    left += list(range(len(neighbors), len(neighbors) + size - len(left)))
    right += list(range(len(neighbors), len(neighbors) + size - len(right)))
    missing_left = [u for u in left for _ in range(degree - (len(neighbors[u]) if u < len(neighbors) else 0))]
    missing_right = [v for v in right for _ in range(degree - (len(neighbors[v]) if v < len(neighbors) else 0))]
    remaining = {u: Counter() for u in left}
    for u, v in original:
        remaining[u][v] += 1
    assert len(missing_left) == len(missing_right)
    for u, v in zip(missing_left, missing_right):
        remaining[u][v] += 1

    colors = {}
    for color in range(degree):
        left_match = {}
        right_match = {}
        for start in left:
            queue = deque([start])
            predecessor = {}
            free = None
            while queue and free is None:
                u = queue.popleft()
                for v in sorted(remaining[u]):
                    if v in predecessor:
                        continue
                    predecessor[v] = u
                    if v not in right_match:
                        free = v
                        break
                    queue.append(right_match[v])
            if free is None:
                raise AssertionError("The regular bipartite graph has no perfect matching")
            while free is not None:
                u = predecessor[free]
                previous = left_match.get(u)
                left_match[u] = free
                right_match[free] = u
                free = previous
        for v, u in right_match.items():
            if (u, v) in original:
                original.remove((u, v))
                colors[min(u, v), max(u, v)] = color
            remaining[u][v] -= 1
            if not remaining[u][v]:
                del remaining[u][v]
    assert not original
    return colors


def parity_cover(order, edges, root=0):
    """Return lifted adjacency, covering map, integer points and base edge colors."""
    edges, neighbors, sides = base_graph(order, edges, root)
    colors = edge_colors(neighbors, sides)
    incidence = [[] for _ in range(order)]
    vectors = []
    for i, (u, v) in enumerate(edges):
        bit = 1 << i
        incidence[u].append((bit, v))
        incidence[v].append((bit, u))
        x, y = DIRECTIONS[colors[u, v]]
        scale = 4**i
        vectors.append((scale * x, scale * y))

    endpoints = {0: root}
    lifted = {}
    points = {0: (0, 0)}
    queue = deque([0])
    while queue:
        mask = queue.popleft()
        lifted[mask] = []
        for bit, vertex in incidence[endpoints[mask]]:
            adjacent = mask ^ bit
            lifted[mask].append(adjacent)
            if adjacent not in endpoints:
                endpoints[adjacent] = vertex
                queue.append(adjacent)
                x, y = points[mask]
                dx, dy = vectors[bit.bit_length() - 1]
                sign = -1 if mask & bit else 1
                points[adjacent] = x + sign * dx, y + sign * dy
            else:
                assert endpoints[adjacent] == vertex
    return edges, neighbors, lifted, endpoints, points, colors


def girth(adjacency, roots):
    shortest = None
    for root in roots:
        distances = {root: 0}
        parents = {root: None}
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adjacency[u]:
                if v not in distances:
                    distances[v] = distances[u] + 1
                    parents[v] = u
                    queue.append(v)
                elif parents[u] != v:
                    length = distances[u] + distances[v] + 1
                    if shortest is None or length < shortest:
                        shortest = length
    return shortest


def normal(point, direction):
    return direction[0] * point[1] - direction[1] * point[0]


def verify(order, edges, root=0):
    edges, base, lifted, covering, points, colors = parity_cover(order, edges, root)
    assert len(set(points.values())) == len(points)
    expected_size = 1 << (len(edges) - order + 1)
    assert Counter(covering.values()) == {v: expected_size for v in range(order)}

    boundary = {1 << i: (1 << u) ^ (1 << v) for i, (u, v) in enumerate(edges)}
    line_counts = [Counter(normal(p, direction) for p in points.values()) for direction in DIRECTIONS]
    used = set()
    reps = {}
    for mask, vertex in covering.items():
        reps.setdefault(vertex, mask)
        parity = 0
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            parity ^= boundary[bit]
            remaining ^= bit
        assert parity == (1 << root) ^ (1 << vertex)
        assert len(lifted[mask]) == len(base[vertex])
        assert {covering[v] for v in lifted[mask]} == base[vertex]
        for adjacent in lifted[mask]:
            assert mask in lifted[adjacent]
            if mask > adjacent:
                continue
            color = colors[edges[(mask ^ adjacent).bit_length() - 1]]
            direction = DIRECTIONS[color]
            value = normal(points[mask], direction)
            assert normal(points[adjacent], direction) == value
            assert line_counts[color][value] == 2
            used.add(color)

    base_girth = girth(base, range(order))
    # XOR by the difference of masks in one fiber is a deck automorphism,
    # since the difference is a cycle mask. One BFS root per fiber suffices.
    lifted_girth = girth(lifted, reps.values())
    assert lifted_girth == (None if base_girth is None else 2 * base_girth)
    edge_count = sum(map(len, lifted.values())) // 2
    print(f"{order}/{len(edges)} base vertices/edges → {len(lifted)}/{edge_count} lifted, "
          f"fiber {expected_size}, girth {base_girth}→{lifted_girth}, {len(used)} slopes")
    return len(used)


if __name__ == "__main__":
    for order, edges, root, expected in (
        (6, product(range(3), range(3, 6)), 0, 3),
        (8, product(range(4), range(4, 8)), 0, 4),
        (5, ((0, v) for v in range(1, 5)), 4, 4),
        (1, (), 0, 0),
    ):
        count = verify(order, edges, root)
        assert count == expected
