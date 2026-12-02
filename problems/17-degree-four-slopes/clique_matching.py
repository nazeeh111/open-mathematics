#!/usr/bin/env python3
"""Exact eight-slope drawings for K4-expanded quartic quotients."""
from collections import deque
from itertools import combinations
from math import gcd


def factor_edges(red, blue):
    factors = tuple(tuple(tuple(cycle) for cycle in factor) for factor in (red, blue))
    order = len({v for cycle in factors[0] for v in cycle})
    if order < 2:
        raise ValueError("The loopless quotient needs at least two vertices")
    edges = []
    roles = [[None] * 4 for _ in range(order)]
    for color, factor in enumerate(factors):
        flat = [v for cycle in factor for v in cycle]
        if len(flat) != order or set(flat) != set(range(order)):
            raise ValueError("Each factor must partition vertices 0..order-1")
        for cycle in factor:
            if len(cycle) < 2:
                raise ValueError("Factor cycles must have length at least two")
            for u, v in zip(cycle, cycle[1:] + cycle[:1]):
                roles[u][2 * color + 1] = len(edges)
                roles[v][2 * color] = len(edges)
                edges.append((u, v, color))
    return edges, roles


def circulation(edges, order):
    """Assign integer flows using the fundamental cycles of a spanning tree."""
    adjacency = [[] for _ in range(order)]
    for i, (u, v, _) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    tree = [[] for _ in range(order)]
    seen, selected = {0}, set()
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v, i in adjacency[u]:
            if v not in seen:
                seen.add(v)
                selected.add(i)
                tree[u].append((v, i))
                tree[v].append((u, i))
                queue.append(v)
    if len(seen) != order:
        raise ValueError("The quotient must be connected")

    flows = [0] * len(edges)
    for power, i in enumerate(i for i in range(len(edges)) if i not in selected):
        weight = 4**power
        u, v, _ = edges[i]
        flows[i] += weight
        parents = {v: None}
        queue = deque([v])
        while u not in parents:
            current = queue.popleft()
            for neighbor, j in tree[current]:
                if neighbor not in parents:
                    parents[neighbor] = current, j
                    queue.append(neighbor)
        current = u
        while current != v:
            previous, j = parents[current]
            flows[j] += weight if edges[j][:2] == (previous, current) else -weight
            current = previous
    if len(set(flows)) != len(edges):
        raise ValueError("The quotient circulation did not distinguish all edges")
    balance = [0] * order
    for (u, v, _), weight in zip(edges, flows):
        balance[u] -= weight
        balance[v] += weight
    assert not any(balance)
    return flows


def expanded_edges(edges, order):
    inside = [(4 * v + a, 4 * v + b) for v in range(order) for a, b in combinations(range(4), 2)]
    linking = [(4 * u + 2 * color + 1, 4 * v + 2 * color) for u, v, color in edges]
    return inside, linking


def points_for(roles, flows, s):
    a, b, c, d = (s, s**3, s**9, s**27)
    points = []
    for red_in, red_out, blue_in, blue_out in roles:
        x, y = flows[blue_in], flows[red_in]
        scale = flows[red_out] - y
        assert scale != 0 and scale == x - flows[blue_out]
        points.extend(((x + scale * a, y), (x + scale * b, y + scale),
                       (x, y + scale * c), (x - scale, y + scale * d)))
    return points


def direction(points, edge):
    u, v = edge
    x, y = points[u]
    a, b = points[v]
    dx, dy = a - x, b - y
    divisor = gcd(dx, dy)
    if dx < 0 or (dx == 0 and dy < 0):
        divisor *= -1
    return dx // divisor, dy // divisor


def line_clear(points, edges):
    if len(set(points)) != len(points):
        return False
    for u, v in edges:
        x, y = points[u]
        a, b = points[v]
        dx, dy = a - x, b - y
        if any(dx * (q - y) == dy * (p - x)
               for w, (p, q) in enumerate(points) if w not in (u, v)):
            return False
    return True


def draw(red, blue):
    """Return integer drawing, internal edges, linking edges and search parameter."""
    quotient, roles = factor_edges(red, blue)
    flows = circulation(quotient, len(roles))
    inside, linking = expanded_edges(quotient, len(roles))
    edges = inside + linking
    # Each port has one variable coordinate and one fixed transverse
    # coordinate inherited from its matching edge. Determinants have
    # variable exponents at most two, so the radix-three substitution
    # keeps distinct monomials separate and gives degree at most 54.
    n = 4 * len(roles)
    assert sorted(port for link in linking for port in link) == list(range(n))
    events = n * (n - 1) // 2 + len(edges) * (n - 2)
    for s in range(2, 3 + 54 * events):
        points = points_for(roles, flows, s)
        if line_clear(points, edges):
            break
    else:
        raise AssertionError("No legal specialization was found before the polynomial bound")
    assert all(direction(points, edge) == ((1, 0) if color == 0 else (0, 1))
               for edge, (_, _, color) in zip(linking, quotient))
    assert len({direction(points, edge) for edge in edges}) <= 8
    return points, inside, linking, s


if __name__ == "__main__":
    examples = (
        ("K5", [(0, 1, 2, 3, 4)], [(0, 2, 4, 1, 3)]),
        ("K4,4", [(0, 4, 1, 5, 2, 6, 3, 7)], [(0, 5, 3, 4, 2, 7, 1, 6)]),
        ("Doubled 4-cycle", [(0, 1, 2, 3)], [(0, 1, 2, 3)]),
        ("Four parallel edges", [(0, 1)], [(0, 1)]),
    )
    for name, red, blue in examples:
        points, inside, linking, parameter = draw(red, blue)
        palette = {direction(points, edge) for edge in inside + linking}
        print(f"{name}: {len(points)} vertices, {len(inside) + len(linking)} edges, "
              f"{len(palette)} slopes, s={parameter}")
