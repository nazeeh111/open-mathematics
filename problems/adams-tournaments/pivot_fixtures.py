"""Cross-check the path cut, edge changes, and cycle-weighted drift by direct recount."""
from itertools import combinations
from triangle_drift import cycle_counts


def report(rows, pivot):
    n = len(rows)
    for i, j in combinations(range(n), 2):
        assert bool(rows[i] & (1 << j)) != bool(rows[j] & (1 << i))
    total = sum(cycle_counts(rows))
    absent = list(rows)
    absent[pivot] = 0
    print("total and cycles through pivot", total, total-sum(cycle_counts(absent)))
    drift = weight = 0
    incident = {}
    for u, v in combinations(range(n), 2):
        if rows[v] & (1 << u):
            u, v = v, u
        modified = list(rows)
        modified[u] ^= 1 << v
        lost = total-sum(cycle_counts(modified))
        modified[v] ^= 1 << u
        delta = sum(cycle_counts(modified))-total
        if u == pivot or v == pivot:
            incident[v if u == pivot else u] = delta
        drift += lost*delta
        weight += lost
    print("incident changes", [incident[i] for i in range(n) if i != pivot])
    print("cycle-edge weighted numerator and denominator", drift, weight)


if __name__ == "__main__":
    report((190,112,242,182,96,64,9,114), 7)
    report((506,508,497,436,256,208,408,16,160), 0)
