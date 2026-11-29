#!/usr/bin/env python3
"""Exhaust cyclic gated lifts in a reduced singleton-preimage graph."""
from collections import deque
from itertools import permutations
import argparse

BASES = (
    ("exception5", "baaed", "acdeb"),
    ("reference6", "baaefd", "acdefb"),
    ("exception7", "facdcaa", "acdefgb"),
    ("mutated9", "facdhaahi", "aidefgbic"),
    ("mutated10", "facdhaahij", "aidefgbijc"),
)


def reverse_distances(base, shifts, gate):
    size, phases = len(base[0]), len(shifts[0])
    prebase = []
    for row in base:
        masks = [0] * (1 << size)
        for x in range(size):
            add = 1 << x
            for mask in range(1 << size):
                if mask & (1 << row[x]):
                    masks[mask] |= add
        prebase.append(masks)
    # Reverse every preimage operation and search from the empty sets.
    size_masks = 1 << size
    incoming = [[] for _ in range(phases * size_masks)]
    for p in range(phases):
        for mask in range(1, size_masks):
            for a in range(len(base)):
                q = shifts[a][p]
                old_image = prebase[a][mask] if p == gate[a] else mask
                incoming[p * size_masks + old_image].append(q * size_masks + mask)
    distance = [-1] * len(incoming)
    queue = deque(p * size_masks for p in range(phases))
    for vertex in queue:
        distance[vertex] = 0
    while queue:
        vertex = queue.popleft()
        for predecessor in incoming[vertex]:
            if distance[predecessor] == -1:
                distance[predecessor] = distance[vertex] + 1
                queue.append(predecessor)
    return [distance[p * size_masks + (1 << x)] for p in range(phases) for x in range(size)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-phases", type=int, default=5)
    parser.add_argument("--max-core", type=int, default=10)
    args = parser.parse_args()
    for name, *rows in BASES:
        if len(rows[0]) > args.max_core:
            continue
        base = [tuple(ord(x) - ord("a") for x in row) for row in rows]
        for k in range(2, args.max_phases + 1):
            best = (-1, None)
            count = unavoidable = 0
            cyclic = tuple((p + 1) % k for p in range(k))
            for other in permutations(range(k)):
                for gate in range(k):
                    distances = reverse_distances(base, (cyclic, other), (0, gate))
                    count += 1
                    unavoidable += -1 in distances
                    if max(distances) > best[0]:
                        best = (max(distances), (other, gate, distances.index(max(distances))))
            print(name, k, count, unavoidable, 2 * len(base[0]) * k - 2, *best, flush=True)


if __name__ == "__main__":
    main()
