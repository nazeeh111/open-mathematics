"""Exact recounts of cycles modulo rotation, independent of path differences."""
from itertools import combinations

ROWS = (266, 148, 329, 258, 493, 335, 267, 365, 2)


def cycle_counts(rows):
    counts = [0] * (len(rows) + 1)

    def extend(root, last, path):
        if rows[last] & (1 << root):
            counts[len(path)] += 1
        for v in range(root + 1, len(rows)):
            if v not in path and rows[last] & (1 << v):
                extend(root, v, path + (v,))

    for root in range(len(rows)):
        extend(root, root, (root,))
    return counts


def main():
    base = cycle_counts(ROWS)
    changes = {}
    weighted = 0
    weight = 0
    for a, b in combinations(range(len(ROWS)), 2):
        assert bool(ROWS[a] & (1 << b)) != bool(ROWS[b] & (1 << a))
        if ROWS[b] & (1 << a):
            a, b = b, a
        rows = list(ROWS)
        rows[a] ^= 1 << b
        rows[b] ^= 1 << a
        delta = sum(cycle_counts(rows)) - sum(base)
        triangles = sum(bool(ROWS[b] & (1 << c)) and bool(ROWS[c] & (1 << a))
                        for c in range(len(rows)))
        weight += triangles
        weighted += triangles * delta
        changes[a, b] = delta
    print("cycles by length 3 through 9:", base[3:])
    print("total, triangle-edge incidences, weighted delta:", sum(base), weight, weighted)
    edge = min(changes, key=changes.get)
    print("most negative change:", edge, changes[edge])


if __name__ == "__main__":
    main()
