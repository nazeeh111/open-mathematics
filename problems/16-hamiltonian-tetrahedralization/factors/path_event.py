"""Incidence and cycle replay for the three-quartic path-event construction."""

from itertools import combinations, pairwise

from strip_kernel import inspect, runs


def fixture():
    cells = set()

    def add(axis, rim):
        for a, b in pairwise(rim):
            cells.add(tuple(sorted((*axis, a, b))))

    add((1, 2), [0, 3, 4, 5, 6, 0])
    add((0, 1), [3, *range(7, 28), 6])
    add((2, 3), [0, 50, 51, 4])
    add((0, 10), [11, 100, 101, 9])
    add((1, 15), [16, 102, 103, 14])
    add((19, 20), [0, 104, 105, 1])
    add((23, 24), [0, 106, 107, 1])
    return cells


def components(graph):
    remaining = set(graph)
    groups = []
    while remaining:
        root = remaining.pop()
        group, stack = {root}, [root]
        while stack:
            for v in graph[stack.pop()] & remaining:
                group.add(v)
                remaining.remove(v)
                stack.append(v)
        groups.append(group)
    return groups


def verify(cells):
    graph, hull, axes = inspect(cells)
    assert len(axes) == 7
    central = (0, 1, 2, 3)
    branch = [t for t in graph if len(graph[t]) > 2]
    assert sum(len(graph[t]) == 4 for t in branch) == 3
    assert len(branch) == 9
    direct = {tuple(sorted((t, s))) for t in branch for s in graph[t] if s in branch}
    assert len(direct) == 4
    removed_sides = {(0, 2), (0, 3), (1, 3)}
    for a, b in direct:
        if central in (a, b):
            continue
        common = set(a) & set(b)
        (side,) = [s for s in combinations(sorted(common), 2) if s not in axes]
        removed_sides.add(side)
    assert len(removed_sides) == 5
    allowed = {
        f: {g for g in neighbors if tuple(sorted(set(f) & set(g))) not in removed_sides}
        for f, neighbors in hull.items()
    }
    assert len(components(allowed)) == 1

    def arc(row0, row1):
        return (
            list(zip(row0, row0[1:]))
            + [(row0[-1], row1[-1])]
            + list(zip(row1, row1[1:]))
        )

    patch_edges = set()
    choices = []
    for left, chain, right in runs(graph):
        assert len(chain) >= 2
        common = set.intersection(*(set(t) for t in chain))
        (axis,) = sorted(e for e in axes if set(e) <= common)
        (left_rim,) = (set(left) & set(chain[0])) - set(axis)
        rim = [left_rim]
        for t in chain:
            (next_rim,) = set(t) - set(axis) - {rim[-1]}
            rim.append(next_rim)
        rows = [[tuple(sorted((p, a, b))) for a, b in pairwise(rim)] for p in axis]
        row0, row1 = rows
        internal = set(row0 + row1)
        patch_edges.update(
            tuple(sorted((a, b))) for a in internal for b in allowed[a] & internal
        )
        if central in (left, right):
            # Travel from the two contacts at the far end to the blocked end and back.
            if left == central:
                row0, row1 = row0[::-1], row1[::-1]
            choices.append([arc(row0, row1)])
        else:
            longitudinal = list(pairwise(row0)) + list(pairwise(row1))
            ends = arc(row0[:-1], row1[:-1]) + [(row0[-1], row1[-1])]
            choices.append([longitudinal, ends])
    fixed = {
        tuple(sorted((f, g))) for f, neighbors in allowed.items() for g in neighbors
    } - patch_edges

    def selected(which):
        g = {f: set() for f in allowed}
        for a, b in [*fixed, *(e for i, c in enumerate(choices) for e in c[which[i]])]:
            g[a].add(b)
            g[b].add(a)
        assert all(len(n) == 2 for n in g.values())
        return g

    which = [0] * len(choices)
    partition = components(selected(which))
    while len(partition) > 1:
        for i, options in enumerate(choices):
            if len(options) < 2:
                continue
            which[i] ^= 1
            new = components(selected(which))
            if len(new) < len(partition):
                partition = new
                break
            which[i] ^= 1
        else:
            raise AssertionError("no circuit merge")
    print(
        f"{len(cells)} cells, {len(hull)} boundary triangles in one Hamiltonian cycle; "
        f"{len(removed_sides)} omitted primal edges."
    )


if __name__ == "__main__":
    verify(fixture())
