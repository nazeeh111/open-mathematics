"""Arbitrarily deep tree obstructions for lists of individually clearable spokes."""
from itertools import product

from pilot import accepts_constraints, named_constraints
from recursive_ports import A, B, RULES, children, compatible, merge

COLORS = frozenset(range(6))
IDENTITY = tuple(range(6))
SWAP_PAIRS = (2, 3, 0, 1, 4, 5)

# Each tuple gives (cap color, two supported colors, lengths beyond the cap).
TWO_LEFT = ((0, (4, 5), (2, 1)),)
TWO_RIGHT = ((1, (4, 5), (1, 2)),)
THREE_LEFT = ((2, (3, 5), (1, 2)),)
THREE_B1 = ((4, (0, 1), (2, 2)), (5, (0, 1), (1, 1)))
THREE_B2 = ((0, (1, 4), (2, 2)), (5, (1, 4), (1, 1)))
THREE_RIGHT = {(3, (0, 5), (1, 1)), (3, (4, 5), (1, 1))}
TWO_LIST = {2, 3}
THREE_LIST = {0, 1, 4}


def check_states():
    for family in (A, B):
        left, right = RULES[family]
        assert merge(left, right) == set(family)
        # Every permitted top cap is realizable with both lower baselines fixed.
        assert merge(left[:1], right[:1]) == set(family)
    assert compatible(TWO_LEFT[0], TWO_RIGHT[0])
    assert {state[0] for state in merge(TWO_LEFT, TWO_RIGHT)} == TWO_LIST

    states = merge(THREE_B1, THREE_B2)
    assert {s for s in states if compatible(THREE_LEFT[0], s)} == THREE_RIGHT
    for variant, other in [(0, 1), (1, 0)]:
        b1, b2 = THREE_B1[variant], THREE_B2[other]
        assert any(s in THREE_RIGHT for s in merge([b1], [b2]))
    assert {s[0] for s in merge(THREE_LEFT, THREE_RIGHT)} == THREE_LIST


class Tree:
    def __init__(self):
        self.edges = []
        self.word = []
        self.depth = [0]

    def attach(self, parent, color):
        child = len(self.depth)
        self.edges.append((parent, child))
        self.word.append(color)
        self.depth.append(self.depth[parent] + 1)
        return child

    def branch(self, parent, family, levels, variant=0):
        cap, support, lengths = family[variant]
        node = self.attach(parent, cap)
        if levels:
            for child_family in children(family):
                self.branch(node, child_family, levels - 1)
        else:
            assert variant == 0
            for color, length in zip(support, lengths):
                tip = self.attach(node, color)
                if length == 2:
                    self.attach(tip, cap)


def make_terminal(size, levels, variant=0):
    tree = Tree()
    if size == 2:
        for family in (TWO_LEFT, TWO_RIGHT):
            tree.branch(0, family, levels)
    elif size == 3:
        tree.branch(0, THREE_LEFT, levels)
        node = tree.attach(0, 3)
        tree.branch(node, THREE_B1, levels, variant)
        tree.branch(node, THREE_B2, levels, 1 - variant)
    else:
        assert size == 4
        tree.attach(0, 4)
        tree.attach(0, 5)
    return tree


def check_terminal(size, radius, offered):
    base = make_terminal(size, radius)
    variants = [base, make_terminal(3, radius, 1)] if size == 3 else [base]
    pendant = (0, len(base.depth))
    augmented = named_constraints(base.edges + [pendant])
    actual = set()
    clear = set()
    for tree in variants:
        assert tree.edges == base.edges
        assert accepts_constraints(named_constraints(tree.edges), tree.word)
        assert all(tree.depth[v] <= 2 or a == b
                   for (_, v), a, b in zip(tree.edges, tree.word, base.word))
        local = {c for (_, v), c in zip(tree.edges, tree.word) if tree.depth[v] <= 2}
        for c in COLORS:
            if accepts_constraints(augmented, tree.word + [c]):
                actual.add(c)
                if c not in local:
                    clear.add(c)
    assert actual == clear == offered
    return base


def exhaustive_two_levels(tree):
    """Enumerate assignments to the six old level-1/2 edges and the pendant."""
    pendant = len(tree.edges)
    incidences, windows = named_constraints(tree.edges + [(0, len(tree.depth))])
    free = [i for i, (_, v) in enumerate(tree.edges) if tree.depth[v] <= 2] + [pendant]
    assert len(free) == 7
    word = tree.word + [None]
    for i in free:
        word[i] = None
    # Check each constraint when its last free edge is assigned.
    rank = {e: i for i, e in enumerate(free)}
    incident_at = [[] for _ in free]
    paths_at = [[] for _ in free]
    for pair in incidences:
        if positions := [rank[e] for e in pair if e in rank]:
            incident_at[max(positions)].append(pair)
    for (a, c), (b, d) in windows:
        path = (a, b, c, d)
        if positions := [rank[e] for e in path if e in rank]:
            paths_at[max(positions)].append(path)

    def extend(i):
        if i == len(free):
            yield word[pendant]
            return
        for color in COLORS:
            word[free[i]] = color
            if any(word[a] == word[b] for a, b in incident_at[i]):
                continue
            if any(word[a] == word[c] and word[b] == word[d] for a, b, c, d in paths_at[i]):
                continue
            yield from extend(i + 1)

    return list(extend(0))


def check_center(trees, descriptors):
    # Check the prescribed coloring before adding the three spokes.
    edges, colors, ports = [], [], []
    offset = 0
    for tree, perm in trees:
        ports.append(offset)
        edges.extend((u + offset, v + offset) for u, v in tree.edges)
        colors.extend(perm[c] for c in tree.word)
        offset += len(tree.depth)
    assert accepts_constraints(named_constraints(edges), colors)
    # The two three-list sites cannot both use their single escape color 4.
    # For the two-list reciprocal pair even an unrestricted third site cannot help.
    for p in product(*(offered for _, offered in descriptors)):
        if len(set(p)) < 3:
            continue
        assert any(p[j] in descriptors[i][0] and p[i] in descriptors[j][0]
                   for i, j in ((0, 1), (1, 2), (0, 2)))

    # Separately color the entire augmented tree strongly with five colors.
    edges.extend((offset, root) for root in ports)
    adj = [[] for _ in range(offset + 1)]
    for edge, (u, v) in enumerate(edges):
        adj[u].append((v, edge))
        adj[v].append((u, edge))
    strong = [None] * len(edges)
    stack = [(offset, None, set())]
    while stack:
        u, parent, forbidden = stack.pop()
        children_here = [(v, e) for v, e in adj[u] if v != parent]
        available = sorted(set(range(5)) - forbidden)
        assert len(available) >= len(children_here)
        chosen = set(available[:len(children_here)])
        for (v, e), c in zip(children_here, available):
            strong[e] = c
        incident = chosen | {strong[e] for v, e in adj[u] if v == parent}
        stack.extend((v, u, incident) for v, _ in children_here)
    assert None not in strong and accepts_constraints(named_constraints(edges), strong)


def verify():
    check_states()
    for radius in range(2, 6):
        two = check_terminal(2, radius, TWO_LIST)
        three = check_terminal(3, radius, THREE_LIST)
        four = check_terminal(4, radius, {0, 1, 2, 3})
        if radius == 2:
            for tree, offered, count in ((two, TWO_LIST, 2), (three, THREE_LIST, 6)):
                choices = exhaustive_two_levels(tree)
                assert len(choices) == count and set(choices) == offered
        descriptor2 = ({0, 1}, TWO_LIST)
        descriptor3 = ({2, 3}, THREE_LIST)
        check_center([(two, IDENTITY), (three, IDENTITY), (three, IDENTITY)],
                     [descriptor2, descriptor3, descriptor3])
        # Grant the third cherry every spoke color and no reciprocal restrictions.
        check_center([(two, IDENTITY), (two, SWAP_PAIRS), (four, IDENTITY)],
                     [descriptor2, ({2, 3}, {0, 1}), (set(), COLORS)])
        print(f"Radius {radius}: two-list and three-list terminals have "
              f"{len(two.edges)} and {len(three.edges)} edges; both obstructions verified.")


if __name__ == "__main__":
    verify()
