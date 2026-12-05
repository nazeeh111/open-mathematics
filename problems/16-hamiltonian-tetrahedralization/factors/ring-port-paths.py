"""Splice disjoint exterior paths into a bipolar ring pulled from rim vertex 0.

A mark at edge (i, i+1) supplies an exterior path in p-port to q-port order.
This tests face incidences and spanning orders on the supplied cells. The
geometric application assumes they form pieces of the stated subdivision.
"""

from itertools import pairwise

P, Q = -1, -2


def tetra(*vertices):
    return frozenset(vertices)


def is_path(row):
    return bool(row) and len(set(row)) == len(row) and all(
        len(a & b) == 3 for a, b in pairwise(row)
    )


def assemble(m, marked):
    assert m >= 3
    columns = [(tetra(0, i, i + 1, P), tetra(0, i, i + 1, Q)) for i in range(1, m - 1)]
    expected = {t for col in columns for t in col}
    paths = [[] for col in columns]
    for i, row in sorted(marked.items()):
        assert 0 <= i < m and is_path(row) and all(len(t) == 4 for t in row)
        edge = {i, (i + 1) % m}
        assert edge | {P} <= row[0] and edge | {Q} <= row[-1]
        assert expected.isdisjoint(row)
        expected.update(row)
        owner = max(1, min(i, m - 2)) - 1
        paths[owner].append(row)

    order, prefix, suffix = [], [], []
    for c, (upper, lower) in enumerate(columns):
        # Across each column the snake reverses sides. The paths are
        # already oriented from p to q, so reverse them in odd columns.
        bands = [r if c % 2 == 0 else r[::-1] for r in paths[c]]
        enter, leave = (upper, lower) if c % 2 == 0 else (lower, upper)
        order.append(enter)
        if bands:
            order.extend(bands.pop(0))
        order.append(leave)
        if c == 0 and bands:
            prefix = bands.pop(0)[::-1]
        if c == len(columns) - 1 and bands:
            suffix = bands.pop(0)[::-1]
        assert not bands

    route = prefix + order + suffix
    assert set(route) == expected and is_path(route)
    return route


def test_path(m, i):
    j = (i + 1) % m
    x, y = m + 2 * i, m + 2 * i + 1
    if i % 2 == 0:
        return [tetra(P, i, j, x), tetra(Q, i, j, x)]
    return [tetra(P, i, j, x), tetra(i, j, x, y), tetra(Q, i, j, y)]


def rejects(m, rows):
    try:
        assemble(m, rows)
    except AssertionError:
        return True
    return False


def main():
    count = 0
    for m in range(3, 13):
        options = [test_path(m, i) for i in range(m)]
        for mask in range(1 << m):
            marked = {i: row for i, row in enumerate(options) if mask & (1 << i)}
            route = assemble(m, marked)
            assert len(route) == 2 * (m - 2) + sum(map(len, marked.values()))
            count += 1
    assert count == 8184

    # A single path may own both ports and is traversed once.
    assemble(3, {i: [tetra(P, Q, i, (i + 1) % 3)] for i in range(3)})
    # Both paths have the correct individual ports but use the same cells.
    overlap = [tetra(P, 2, 3, 4), tetra(Q, 2, 3, 4)]
    assert rejects(6, {2: overlap, 3: overlap})
    # The two cells are adjacent but the second omits the required q port.
    assert rejects(6, {2: [tetra(P, 2, 3, 9), tetra(10, 2, 3, 9)]})
    print(f"{count} masks on rings of sizes 3 through 12 passed; "
          "overlap and missing-port controls rejected.")


if __name__ == "__main__":
    main()
