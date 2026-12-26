"""Apply the incidence calculation to plantri -ac4 ASCII output."""

import sys
from collections import Counter

from states import Instance, edge, rim


def check(source):
    counts = Counter()
    for line in source:
        n, code = line.split()
        ring = [[ord(c) - 97 for c in neighbors] for neighbors in code.split(",")]
        assert len(ring) == int(n) <= 26
        assert all(
            len(r) == len(set(r)) and min(r) >= 0 and max(r) < int(n) for r in ring
        )
        counts["read"] += 1
        odd = {i for i, r in enumerate(ring) if len(r) % 2}
        if len(odd) not in (2, 4):
            continue
        faces = [
            (i, a, b) for i, r in enumerate(ring) for a, b in rim(r) if i < min(a, b)
        ]
        edges = {edge(i, j) for i, r in enumerate(ring) for j in r}
        assert all(len(set(ring[i]) & set(ring[j])) == 2 for i, j in edges)
        found = False
        for e in sorted(edges):
            f = tuple(sorted(odd ^ set(e)))
            if f not in edges:
                continue
            found = True
            counts["ordered"] += 1
            G = Instance(faces, e, f)
            for used, (rows, degree, coefficient, trees, one), cycle in G.replay():
                assert len(set(cycle)) == len(faces) and coefficient
                counts["pairs"] += rows
                counts["forests"] += trees
                counts["one_winding"] += one
                counts["opposite" if used[1] - used[0] == 2 else "adjacent"] += 1
                counts["positive_degree"] += degree > 0
                counts["need_winding"] += trees == 0
            counts["excluded_groups"] += G.excluded_groups
        counts["eligible"] += found
    assert counts["ordered"] > 0 and counts["opposite"] == 2 * counts["ordered"]
    for item in sorted(counts):
        print(item, counts[item])


if __name__ == "__main__":
    check(sys.stdin)
