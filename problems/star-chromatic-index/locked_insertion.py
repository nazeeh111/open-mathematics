"""Check the sharp edit-depth example for insertion into a prescribed star five-coloring."""
from itertools import permutations, product

from pilot import accepts_constraints, direct_accepts, named_constraints


def component(site):
    """Return one tree, its prescribed colors, two first flanks and two repair edges."""
    edges, colors, flanks, repairs = [], [], [], []

    def add(u, v, color):
        edges.append((u, v))
        colors.append(color)
        return len(edges) - 1

    root = 100 * site
    for a in (0, 1):
        child = root + 1 + 10 * a
        flanks.append(add(root, child, a))
        other = sorted(set(range(5)) - {a, 2, 3})
        for i, (h, d) in enumerate(zip((2, 3), other)):
            tip = child + 1 + 4 * i
            edge = add(child, tip, h)
            if h == 2:
                repairs.append(edge)
            add(tip, tip + 1, a)
            add(tip, tip + 2, d)
            add(tip + 2, tip + 3, h)
    return edges, colors, flanks, repairs


def verify():
    edges, colors, first, options = [], [], [], []
    spokes = [(100 * site, 300) for site in range(3)]
    for site, spoke in enumerate(spokes):
        tree, old, flanks, repairs = component(site)
        offset = len(edges)
        first.append([offset + e for e in flanks])
        if site == 1:
            depth_two = [offset + e for e in repairs]
        edges.extend(tree)
        colors.extend(old)

        # Every global solution restricts to a solution on each tree with its spoke.
        constraints = named_constraints(tree + [spoke])
        valid = []
        for left, right, new in product(range(6), repeat=3):
            local = old + [new]
            local[flanks[0]], local[flanks[1]] = left, right
            if accepts_constraints(constraints, local):
                valid.append((left, right, new))
        options.append(valid)

    assert len(edges) == 54 and set(colors) == set(range(5))
    assert len(named_constraints(edges)[1]) == 84
    assert direct_accepts(edges, colors)
    expected = [(0, 1, 4), (0, 1, 5), (0, 5, 1), (0, 5, 4), (5, 1, 0), (5, 1, 4)]
    assert all(valid == expected for valid in options)
    joined = edges + spokes
    checks = named_constraints(joined)
    tested = 0
    for choice in product(*options):
        trial = colors + [row[2] for row in choice]
        for (left, right), (a, b, _) in zip(first, choice):
            trial[left], trial[right] = a, b
        assert not accepts_constraints(checks, trial)
        tested += 1
    assert tested == 216

    witness = colors + [4, 2, 5]
    assert len(depth_two) == 2
    for e in depth_two:
        assert witness[e] == 2
        witness[e] = 5
    assert direct_accepts(joined, witness)
    return tested


def verify_edit_count():
    """A prescribed five-coloring can require changes to two old edges anywhere."""
    edges, colors, spokes = [], [], []
    branch = [(0, 1), (0, 2), (1, 3), (3, 4), (1, 5), (5, 6), (2, 7), (7, 8)]
    for site in range(3):
        root = 10 * site
        edges.extend((root + u, root + v) for u, v in branch)
        colors.extend([0, 1, 2, 0, 3, 0, 4, 1])
        spokes.append((root, 30))
    assert direct_accepts(edges, colors)
    joined = edges + spokes
    tests = named_constraints(joined)
    checked = 0
    for e in range(len(edges)):
        for replacement in range(6):
            # Retaining the old color also checks all zero-edit assignments.
            trial = colors.copy()
            trial[e] = replacement
            for spoke_colors in permutations(range(6), 3):
                assert not accepts_constraints(tests, trial + list(spoke_colors))
                checked += 1
    assert checked == 17280
    witness = colors + [2, 3, 5]
    assert (witness[2], witness[12]) == (2, 3)
    witness[2] = witness[12] = 5
    assert direct_accepts(joined, witness)
    return checked


if __name__ == "__main__":
    print(f"{verify()} locally admissible combinations, zero first-level repairs; "
          "explicit two-edge, second-level repair verified.")
    print(f"{verify_edit_count()} single-edge and spoke choices ruled out on the "
          "24-edge forest; two edits suffice.")
