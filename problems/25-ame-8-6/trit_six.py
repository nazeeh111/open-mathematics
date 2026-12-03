"""Exact logical Weyl enumeration of a rank-six eight-qutrit stabilizer."""
from collections import Counter, defaultdict
from itertools import combinations, product

# F3 entries, in physical site order 0,...,7.
GRAPH = tuple(tuple(map(int, row)) for row in (
    "01001210", "10101210", "01020222", "00200221",
    "11000021", "22220021", "11222202", "00211120",
))
CHECKS = ((0, 2, 2, 0, 2, 2, 1, 1), (1, 0, 2, 0, 2, 1, 0, 0))


def dot(left, right):
    return sum(x*y for x, y in zip(left, right)) % 3


def logical_supports():
    supports = defaultdict(set)
    stabilizer_weights = Counter()
    assert all(GRAPH[i][j] == GRAPH[j][i] for i, j in combinations(range(8), 2))
    for shift in product(range(3), repeat=8):
        syndrome = tuple(dot(row, shift) for row in CHECKS)
        graph_phase = [dot(row, shift) for row in GRAPH]
        for displacement in product(range(3), repeat=2):
            label = syndrome + displacement
            mask = sum(1 << i for i in range(8) if shift[i] or
                       (graph_phase[i] + sum(b * row[i] for b, row in
                                            zip(displacement, CHECKS))) % 3)
            supports[label].add(mask)
            if label == (0, 0, 0, 0):
                stabilizer_weights[mask.bit_count()] += 1
    assert sum(stabilizer_weights.values()) == 729
    assert stabilizer_weights[0] == 1 and min(set(stabilizer_weights) - {0}) >= 5
    return supports


def main():
    supports = logical_supports()
    minima = Counter(min(mask.bit_count() for mask in masks) for masks in supports.values())
    assert minima == {0: 1, 3: 28, 4: 52}
    print("Logical minimum weights:", sorted(minima.items()))
    cut_groups = {}
    for sites in combinations(range(8), 4):
        cut = sum(1 << i for i in sites)
        cut_groups[cut] = frozenset(label for label, masks in supports.items()
                                    if any(m & cut == m for m in masks))
    assert all(len(group) == 9 for group in cut_groups.values())
    def commute(a, b):
        return dot(a[:2], b[2:]) == dot(b[:2], a[2:])
    abelian = Counter(g for g in cut_groups.values() if all(commute(a, b)
                      for a, b in combinations(g, 2)))
    assert Counter(abelian.values()) == {2: 9, 6: 1}
    for i in range(8):
        seen = frozenset.union(*(g for cut, g in cut_groups.items() if cut & (1 << i)))
        missing = sorted(set(supports) - seen)
        assert len(missing) == (2 if i in (1, 5, 7) else 0)
        print("Site", i, "missing logical labels:", missing)


if __name__ == "__main__":
    main()
