#!/usr/bin/env python3
"""Verify two complete K_12 filtrations over every coefficient field."""
import json
from itertools import combinations


def filtration(a, b, growth):
    left = tuple(range(1, 2 * a, 2))
    right = tuple(i for i in range(1, a + b + 1) if i not in left)
    assert len(right) == b
    edges = list(combinations(range(1, a + b + 1), 2))
    cross = [edge for edge in edges if (edge[0] in left) != (edge[1] in left)]
    order = sorted(cross, key=lambda edge: (edge[1], edge[0]))
    parts = {"L": left, "R": right}
    sizes = {"L": 1, "R": 1}
    for part in growth:
        vertices = parts[part]
        size = sizes[part]
        order.extend((v, vertices[size]) for v in vertices[:size])
        sizes[part] += 1
    present = set(order)
    order.extend(edge for edge in edges if edge not in present)
    assert len(order) == len(edges) and set(order) == set(edges)
    return order


def unit_rank(rows):
    """A unit pivot has rank one over Z and survives reduction to any field."""
    rows = [row.copy() for row in rows]
    rank = 0
    while rows:
        pivot = next(((i, j) for i, row in enumerate(rows)
                      for j, value in row.items() if abs(value) == 1), None)
        if pivot is None:
            assert all(not row for row in rows), "nonzero residual with no unit pivot"
            return rank
        i, j = pivot
        row = rows.pop(i)
        for current in rows:
            multiple = current.get(j, 0) * row[j]
            if multiple:
                for column, value in row.items():
                    updated = current.get(column, 0) - multiple * value
                    if updated:
                        current[column] = updated
                    else:
                        current.pop(column, None)
        rank += 1
    return rank


def betti_sequence(n, order):
    edge_ids = {}
    vertices = range(1, n + 1)
    component = {vertex: vertex for vertex in vertices}
    triangles = []
    values = []
    for edge in order:
        u, v = edge
        edge_ids[edge] = len(edge_ids)
        old, new = component[v], component[u]
        component = {vertex: (new if label == old else label)
                     for vertex, label in component.items()}
        for w in vertices:
            if w in edge:
                continue
            x, y, z = sorted((u, v, w))
            boundary = ((x, y), (y, z), (x, z))
            if all(e in edge_ids for e in boundary):
                triangles.append({edge_ids[e]: c for e, c in zip(boundary, (1, 1, -1))})
        graph_cycle_rank = len(edge_ids) - n + len(set(component.values()))
        values.append(graph_cycle_rank - unit_rank(triangles))
    return values


def main():
    data = {}
    for a, b, growth, expected in [
        # Theorem 31 grows (1, 1) to (4, 4) and then (5, 5).
        (6, 6, "LLLRRRLRL", (395, 124)),
        (5, 7, "RRRRRLLLR", (370, 150)),
    ]:
        order = filtration(a, b, growth)
        values = betti_sequence(a + b, order)
        pivot = a * b
        before, after = sum(values[:pivot]), sum(values[pivot:])
        assert (before, after) == expected, (a, b, before, after)
        data[f"K_{a},{b}"] = dict(edges=order, betti_1=values, total=before + after,
                                   before=before, after=after)
    print(json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    main()
