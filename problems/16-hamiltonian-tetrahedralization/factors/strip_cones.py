"""Check local path substitutions in factors/strip-cones.md (standard library)."""
from itertools import combinations, product


def path_edges(path):
    return {frozenset((a, b)) for a, b in zip(path, path[1:])}


def check(rung, contacts):
    paths = [[(r, c) for c in range(3)] for r in range(len(contacts))]
    if rung:
        top = next(iter(contacts[0]), 0)
        bottom = next(iter(contacts[1]), 0)
        if top == bottom:
            route = paths[0] + paths[1][::-1]
        else:
            route = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (1, 2)]
        paths = [[(r, 2 - c if top == 2 else c) for r, c in route]]

    used = [v for path in paths for v in path]
    assert len(used) == len(set(used)) == 3 * len(contacts)
    edges = set().union(*(path_edges(path) for path in paths))
    assert all(abs(r - s) + abs(c - d) == 1
               for ((r, c), (s, d)) in (tuple(e) for e in edges))
    for component in paths:
        outside = [(r, c) for r, c in component if c in contacts[r]]
        assert all(v in (component[0], component[-1]) for v in outside)
        rows = {r for r, _ in component}
        assert len(rows) == (2 if rung else 1)
        assert set(outside) == {(r, c) for r in rows for c in contacts[r]}
    return 1


if __name__ == '__main__':
    options = [set(s) for k in range(3) for s in combinations((0, 2), k)]
    no_rung = sum(check(False, pair) for pair in product(options, repeat=2))
    rung = sum(check(True, pair) for pair in product(options[:3], repeat=2))
    one_row = sum(check(False, [row]) for row in options)
    print(f'{no_rung} separate-row, {rung} joined-row and {one_row} pole-apex cases passed')
