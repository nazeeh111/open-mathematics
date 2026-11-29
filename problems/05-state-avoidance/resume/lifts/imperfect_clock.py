#!/usr/bin/env python3
"""Sample incompatible clocks with a noncommuting binary core and two portals."""
from random import Random
import argparse
from gates import BASES, reverse_distances as clean_distances
from portals import reverse_distances, strongly_connected, synchronizing


def cycle_count(row):
    reached = set()
    cycles = 0
    for x in range(len(row)):
        path = set()
        while x not in reached and x not in path:
            path.add(x)
            x = row[x]
        cycles += x in path
        reached.update(path)
    return cycles


def build(base, shifts, gates, edits):
    m, k = len(base[0]), len(shifts[0])
    rows = [[shifts[a][p] * m + (row[x] if p == gates[a] else x)
             for p in range(k) for x in range(m)] for a, row in enumerate(base)]
    for a, (x, y) in enumerate(edits):
        rows[a][x] = y
    return rows


def generate(m, k, random):
    while True:
        shifts = tuple(tuple(random.sample(range(k), k)) for _ in range(2))
        a, b = shifts
        if any(a[b[p]] != b[a[p]] for p in range(k)):
            break
    gates = tuple(random.sample(range(k), 2))
    edits = []
    for shift in shifts:
        source = random.randrange(m * k)
        target_phase = random.choice([p for p in range(k) if p != shift[source // m]])
        edits.append((source, target_phase * m + random.randrange(m)))
    return shifts, gates, tuple(edits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=600)
    args = parser.parse_args()
    random = Random(0xC10C2026)
    for name, *encoded in (BASES[0], BASES[2], BASES[3]):
        m = len(encoded[0])
        base = [tuple(ord(x) - ord("a") for x in row) for row in encoded]
        assert any(base[0][base[1][x]] != base[1][base[0][x]] for x in range(m))
        for k in (3, 4):
            seen = set()
            eligible = connected = synced = failures = 0
            best, witness = -1, None
            best_gain, gain_witness = 0, None
            while len(seen) < args.samples:
                clocks = generate(m, k, random)
                if clocks in seen:
                    continue
                seen.add(clocks)
                rows = build(base, *clocks)
                if min(len(set(row)) for row in rows) < 4 or min(map(cycle_count, rows)) < 2:
                    continue
                eligible += 1
                if strongly_connected(rows):
                    connected += 1
                    if synchronizing(rows):
                        synced += 1
                        distances = reverse_distances(rows)
                        shifts, gates, _ = clocks
                        baseline = clean_distances(base, shifts, gates)
                        for target, (actual, before) in enumerate(zip(distances, baseline)):
                            if before >= 0 and actual - before > best_gain:
                                best_gain = actual - before
                                gain_witness = (*clocks, target, before, actual)
                        maximum = max(distances)
                        failures += maximum > 2 * m * k - 2
                        if maximum > best:
                            best = maximum
                            witness = (*clocks, distances.index(maximum))
            print(name, k, len(seen), eligible, connected, synced, failures,
                  best, witness, best_gain, gain_witness, sep=" | ", flush=True)


if __name__ == "__main__":
    main()
