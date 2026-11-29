#!/usr/bin/env python3
"""Sample binary lifts with one inter-phase portal in each letter."""
from random import Random
import argparse
from gates import BASES
from portals import lifted_rows, reverse_distances, strongly_connected, synchronizing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=800)
    args = parser.parse_args()
    random = Random(0xC10C)
    for name, *encoded in (BASES[0], BASES[2]):
        m = len(encoded[0])
        base = [tuple(ord(x) - ord("a") for x in row) for row in encoded]
        for k in (2, 3):
            rows = lifted_rows(base, k)
            portals = [
                [(x, y) for x, old in enumerate(row) for y in range(m * k)
                 if old // m != y // m]
                for row in rows
            ]
            population = len(portals[0]) * len(portals[1])
            connected = synced = failures = 0
            best, witness = -1, None
            codes = random.sample(range(population), min(args.samples, population))
            for code in codes:
                i, j = divmod(code, len(portals[1]))
                left, right = portals[0][i], portals[1][j]
                changed = [row[:] for row in rows]
                changed[0][left[0]] = left[1]
                changed[1][right[0]] = right[1]
                if strongly_connected(changed):
                    connected += 1
                    if synchronizing(changed):
                        synced += 1
                        distances = reverse_distances(changed)
                        maximum = max(distances)
                        failures += maximum > 2 * m * k - 2
                        if maximum > best:
                            best = maximum
                            witness = (left, right, distances.index(maximum))
            print(name, k, len(codes), population, connected, synced, failures, best, witness, flush=True)


if __name__ == "__main__":
    main()
