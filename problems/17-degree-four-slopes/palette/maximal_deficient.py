#!/usr/bin/env python3
"""Enumerate connected edge-maximal nonregular graphs of maximum degree four."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from math import comb, factorial, prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from small_quartic_graphs import isomorphism_count, possible, signatures


def labeled_graphs(order, deficient_degrees):
    """Fix the degree order and the first vertex's regular neighbors."""
    count = len(deficient_degrees)
    degrees = [d - (count - 1) for d in deficient_degrees] + [4] * (order - count)
    masks = [((1 << count) - 1) ^ (1 << v) for v in range(count)] + [0] * (order - count)

    def extend(v):
        if v == order:
            yield tuple(masks)
            return
        choices = [u for u in range(max(count, v + 1), order) if degrees[u] > 0]
        if v == 0:
            if degrees[v] > len(choices):
                return
            neighborhoods = (choices[:degrees[v]],)
        else:
            neighborhoods = combinations(choices, degrees[v])
        for neighbors in neighborhoods:
            for u in neighbors:
                degrees[u] -= 1
            if possible(tuple(sorted(degrees[v + 1:]))):
                for u in neighbors:
                    masks[u] |= 1 << v
                    masks[v] |= 1 << u
                yield from extend(v + 1)
                for u in neighbors:
                    masks[u] ^= 1 << v
                    masks[v] ^= 1 << u
            for u in neighbors:
                degrees[u] += 1

    if possible(tuple(sorted(degrees))):
        yield from extend(0)


def connected(masks):
    reached = pending = 1
    while pending:
        bit = pending & -pending
        pending ^= bit
        fresh = masks[bit.bit_length() - 1] & ~reached
        reached |= fresh
        pending |= fresh
    return reached.bit_count() == len(masks)


def representatives(order):
    # Adding a nonedge is allowed exactly when both endpoints have degree
    # below four, so maximality is equivalent to the deficient set being a
    # clique. Its size is at most four because all its degrees are at most 3.
    result = []
    labeled = 0
    for count in range(1, min(order, 4) + 1):
        for profile in combinations_with_replacement(range(count - 1, 4), count):
            buckets = {}
            fixed = 0
            for graph in labeled_graphs(order, profile):
                if not connected(graph):
                    continue
                fixed += 1
                marks = signatures(graph)
                group = buckets.setdefault(tuple(sorted(marks)), [])
                if not any(isomorphism_count(graph, other, marks, other_marks, first_only=True)
                           for other, other_marks in group):
                    group.append((graph, marks))

            profile_labeled = 0
            for group in buckets.values():
                for graph, marks in group:
                    automorphisms = isomorphism_count(graph, graph, marks, marks)
                    edges = [(u, v) for u, neighbors in enumerate(graph)
                             for v in range(u + 1, order) if (neighbors >> v) & 1]
                    assert tuple(mask.bit_count() for mask in graph) == profile + (4,) * (order - count)
                    assert all((graph[u] >> v) & 1 for u, v in combinations(range(count), 2))
                    result.append({"order": order, "edges": edges, "automorphisms": automorphisms})
                    profile_labeled += factorial(order) // automorphisms

            multiplicities = Counter(profile + (4,) * (order - count))
            profile_orders = factorial(order) // prod(factorial(k) for k in multiplicities.values())
            first_regular_degree = profile[0] - (count - 1)
            assert profile_labeled == fixed * profile_orders * comb(order - count, first_regular_degree)
            labeled += profile_labeled
    return result, labeled


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write JSON catalogue here")
    args = parser.parse_args()
    catalogue = []
    for order in range(1, 10):
        reps, labeled = representatives(order)
        catalogue.extend(reps)
        print(f"{order} vertices: {len(reps)} representatives, {labeled} labeled graphs", flush=True)
    if args.output:
        args.output.write_text(json.dumps(catalogue, indent=2) + "\n")


if __name__ == "__main__":
    main()
