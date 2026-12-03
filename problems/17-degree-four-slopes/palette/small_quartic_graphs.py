#!/usr/bin/env python3
"""Enumerate all connected simple quartic graphs on five through nine vertices.

JSON output is a list of objects containing order, edges (zero-based endpoint
pairs), and automorphisms (the order of the automorphism group).
"""
import argparse
from functools import cache
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path


@cache
def possible(degrees):
    """Test the remaining degree sequence by the Erdős–Gallai inequalities."""
    if any(d < 0 or d >= len(degrees) for d in degrees):
        return False
    degrees = sorted(degrees, reverse=True)
    total = sum(degrees)
    if total % 2:
        return False
    return all(sum(degrees[:k]) <= k * (k - 1) + sum(min(k, d) for d in degrees[k:])
               for k in range(1, len(degrees)))


def labeled_with_fixed_first_neighborhood(order):
    """Every first neighborhood appears equally often by permuting nonzero labels."""
    degrees = [0] + [3] * 4 + [4] * (order - 5)
    masks = [30] + [1] * 4 + [0] * (order - 5)

    def extend(v):
        if v == order:
            yield tuple(masks)
            return
        choices = [u for u in range(v + 1, order) if degrees[u]]
        for neighbors in combinations(choices, degrees[v]):
            for u in neighbors:
                degrees[u] -= 1
            if possible(tuple(degrees[v + 1:])):
                for u in neighbors:
                    masks[u] |= 1 << v
                    masks[v] |= 1 << u
                yield from extend(v + 1)
                for u in neighbors:
                    masks[u] ^= 1 << v
                    masks[v] ^= 1 << u
            for u in neighbors:
                degrees[u] += 1

    return extend(1)


def signatures(masks):
    marks = []
    for u, neighbors in enumerate(masks):
        counts = [[], []]
        for v, other in enumerate(masks):
            if u != v:
                counts[(neighbors >> v) & 1].append((neighbors & other).bit_count())
        marks.append(tuple(tuple(sorted(c)) for c in counts))
    return marks


def isomorphism_count(left, right, left_marks, right_marks, first_only=False):
    """Count all adjacency-preserving bijections, or stop after the first."""
    choices = [[v for v, other in enumerate(right_marks) if other == mark] for mark in left_marks]
    order = sorted(range(len(left)), key=lambda u: len(choices[u]))
    matched = []

    def extend(index, occupied):
        if index == len(order):
            return 1
        u = order[index]
        count = 0
        for v in choices[u]:
            if (occupied >> v) & 1:
                continue
            if any(((left[u] >> a) & 1) != ((right[v] >> b) & 1) for a, b in matched):
                continue
            matched.append((u, v))
            count += extend(index + 1, occupied | (1 << v))
            matched.pop()
            if first_only and count:
                break
        return count

    return extend(0, 0)


def representatives(order):
    if not 5 <= order <= 9:
        raise ValueError("The supported orders are 5..9, where quartic graphs are connected")
    buckets = {}
    fixed = 0
    for graph in labeled_with_fixed_first_neighborhood(order):
        fixed += 1
        marks = signatures(graph)
        key = tuple(sorted(marks))
        group = buckets.setdefault(key, [])
        if not any(isomorphism_count(graph, other, marks, other_marks, first_only=True)
                   for other, other_marks in group):
            group.append((graph, marks))
    result = []
    for group in buckets.values():
        for graph, marks in group:
            automorphisms = isomorphism_count(graph, graph, marks, marks)
            edges = [(u, v) for u, neighbors in enumerate(graph)
                     for v in range(u + 1, order) if (neighbors >> v) & 1]
            assert len(edges) == 2 * order and all(mask.bit_count() == 4 for mask in graph)
            result.append({"order": order, "edges": edges, "automorphisms": automorphisms})
    labeled = fixed * comb(order - 1, 4)
    assert sum(factorial(order) // graph["automorphisms"] for graph in result) == labeled
    return result, labeled


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write JSON catalogue here")
    args = parser.parse_args()
    catalogue = []
    for order in range(5, 10):
        reps, labeled = representatives(order)
        catalogue.extend(reps)
        print(f"{order} vertices: {len(reps)} representatives, {labeled} labeled graphs", flush=True)
    if args.output:
        args.output.write_text(json.dumps(catalogue, indent=2) + "\n")


if __name__ == "__main__":
    main()
