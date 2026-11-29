#!/usr/bin/env python3
"""Scan single inter-phase portals in binary common-gate lifts."""
from collections import deque
from itertools import combinations
import argparse
from gates import BASES


def closure(start, edges):
    reached = {start}
    todo = [start]
    for source in todo:
        for destination in edges[source]:
            if destination not in reached:
                todo.append(destination)
                reached.add(destination)
    return reached


def strongly_connected(rows):
    n = len(rows[0])
    incoming = [[] for _ in range(n)]
    for row in rows:
        for source, destination in enumerate(row):
            incoming[destination].append(source)
    return len(closure(0, list(zip(*rows)))) == n and len(closure(0, incoming)) == n


def synchronizing(rows):
    n = len(rows[0])
    pairs = tuple(combinations(range(n), 2))
    index = {pair: i for i, pair in enumerate(pairs)}
    diagonal = len(pairs)
    incoming = [[] for _ in range(diagonal + 1)]
    for i, (x, y) in enumerate(pairs):
        for row in rows:
            a, b = row[x], row[y]
            destination = diagonal if a == b else index[min(a, b), max(a, b)]
            incoming[destination].append(i)
    return len(closure(diagonal, incoming)) == diagonal + 1


def avoidance_distances(rows):
    n = len(rows[0])
    full = (1 << n) - 1
    common = full
    distances = [0] * n
    images = deque([(full, 0)])
    visited = {full}
    powers = [[1 << y for y in row] for row in rows]
    while images:
        subset, depth = images.popleft()
        pending = subset
        next_images = [0] * len(rows)
        while pending:
            low = pending & -pending
            source = low.bit_length() - 1
            pending ^= low
            for letter, row in enumerate(powers):
                next_images[letter] |= row[source]
        for image in next_images:
            newly_avoided = common & ~image
            while newly_avoided:
                low = newly_avoided & -newly_avoided
                distances[low.bit_length() - 1] = depth + 1
                newly_avoided ^= low
            common &= image
            if not common:
                return distances
            if image not in visited:
                visited.add(image)
                images.append((image, depth + 1))
    raise ValueError("Some targets are unavoidable")


def reverse_distances(rows):
    n = len(rows[0])
    preimages = [[0] * n for _ in rows]
    for letter, row in enumerate(rows):
        for source, destination in enumerate(row):
            preimages[letter][destination] |= 1 << source
    distances = []
    for target in range(n):
        singleton = 1 << target
        queue = deque([(singleton, 0)])
        seen = {singleton}
        found = False
        while queue and not found:
            subset, depth = queue.popleft()
            next_images = [0] * len(rows)
            pending = subset
            while pending:
                low = pending & -pending
                destination = low.bit_length() - 1
                pending ^= low
                for letter, row in enumerate(preimages):
                    next_images[letter] |= row[destination]
            for image in next_images:
                if not image:
                    distances.append(depth + 1)
                    found = True
                    break
                if image not in seen:
                    seen.add(image)
                    queue.append((image, depth + 1))
        if not found:
            raise ValueError("Some targets are unavoidable")
    return distances


def lifted_rows(base, k):
    m = len(base[0])
    return [
        [
            ((phase + 1) % k) * m + (row[x] if phase == 0 else x)
            for phase in range(k)
            for x in range(m)
        ]
        for row in base
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-phases", type=int,
                        help="Override the default of four for cores up to seven states and three otherwise")
    parser.add_argument("--max-core", type=int, default=10)
    args = parser.parse_args()
    for name, *encoded in BASES:
        m = len(encoded[0])
        if m > args.max_core:
            continue
        base = [tuple(ord(x) - ord("a") for x in row) for row in encoded]
        max_phases = args.max_phases if args.max_phases is not None else (4 if m <= 7 else 3)
        for k in range(2, max_phases + 1):
            rows = lifted_rows(base, k)
            expected = avoidance_distances(base)
            exact = reverse_distances(rows)
            formula = [1 + (d - 1) * k + ((p - 1) % k) for p in range(k) for d in expected]
            assert exact == formula
            assert not synchronizing(rows)
            count = connected = synced = failures = 0
            best, witness = -1, None
            for letter, row in enumerate(rows):
                for source, old in enumerate(row):
                    for destination in range(m * k):
                        if destination // m == old // m:
                            continue
                        count += 1
                        row[source] = destination
                        if strongly_connected(rows):
                            connected += 1
                            if synchronizing(rows):
                                synced += 1
                                distances = reverse_distances(rows)
                                maximum = max(distances)
                                failures += maximum > 2 * m * k - 2
                                if maximum > best:
                                    best = maximum
                                    witness = (letter, source, destination, distances.index(maximum))
                        row[source] = old
            print(name, k, count, connected, synced, failures, best, witness, flush=True)


if __name__ == "__main__":
    main()
