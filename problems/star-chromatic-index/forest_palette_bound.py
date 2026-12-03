"""Check the first uniform tree depth forcing a prescribed opposite flank pair.

The root has three children, every other internal vertex has two, and leaves
are cut terminals. Choose a strong coloring of the tree in five names. Up
to permutations of isomorphic child branches its root palette determines
the color assignment. At each cut edge record its two inside flank colors.
"""

from collections import Counter, defaultdict
from itertools import combinations

COLORS = frozenset(range(5))
PAIRS = [frozenset(p) for p in combinations(sorted(COLORS), 2)]


def tree_flank_pairs(root_missing, depth):
    """Construct one colored cubic ball and check strongness on actual edges."""
    root_palette = COLORS - root_missing
    # Rows are vertex, next-level edge colors, and its full incident palette.
    layer = [(0, root_palette, root_palette)]
    edges = []
    next_vertex = 1
    for _ in range(depth):
        children = []
        for parent, outgoing, palette in layer:
            child_outgoing = COLORS - palette
            for color in sorted(outgoing):
                child = next_vertex
                next_vertex += 1
                edges.append((parent, child, color))
                children.append((child, child_outgoing, child_outgoing | {color}))
        layer = children

    incident = defaultdict(set)
    for parent, child, color in edges:
        assert color not in incident[parent] and color not in incident[child]
        incident[parent].add(color)
        incident[child].add(color)
    for parent, child, color in edges:
        assert incident[parent] & incident[child] == {color}
    terminals = {child for child, _, _ in layer}
    return Counter(frozenset(incident[parent] - {color})
                   for parent, child, color in edges if child in terminals)


def walk_endpoints(root_missing, depth):
    """Endpoints of nonbacktracking walks in the Petersen disjoint-pair model."""
    states = {(None, root_missing)}
    for _ in range(depth):
        states = {(current, new)
                  for previous, current in states
                  for new in PAIRS if previous != new and current.isdisjoint(new)}
    return {current for _, current in states}


def verify():
    forbidden = frozenset((0, 1))
    counts = []
    for depth in range(1, 6):
        success = []
        for root in PAIRS:
            seen = tree_flank_pairs(root, depth)
            assert set(seen) == walk_endpoints(root, depth)
            if depth == 5:
                assert seen == {pair: (12 if pair == root else 4) for pair in PAIRS}
            if forbidden not in seen:
                success.append(root)
        counts.append(len(success))
        if depth == 4:
            assert success == [forbidden]
    assert counts == [7, 4, 4, 1, 0]
    print("Acceptable root palettes at depths 1 through 5:", counts)


if __name__ == '__main__':
    verify()
