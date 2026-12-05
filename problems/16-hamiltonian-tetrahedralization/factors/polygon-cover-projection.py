"""Check repeated visits to the bottom polygon in a vertex cone of an even prism."""

from itertools import groupby, pairwise


def check(m):
    # The two copies of the convex polygon (i,i*i) form a right prism.
    apex = m
    bottom = frozenset(range(m))
    top = frozenset(range(m, 2*m))
    sides = [frozenset((i, (i+1) % m, m+i, m+(i+1) % m)) for i in range(m)]
    star = [sides[0], top, sides[-1]]
    rows = []
    base_visits = []
    for i in range(1, m-1, 2):
        row = []
        for j in [i, i+1]:
            triples = [(j, m+j, m+j+1), (j, j+1, m+j+1), (0, j, j+1)]
            section = [(frozenset((*tri, apex)), f)
                       for tri, f in zip(triples, [sides[j], sides[j], bottom])]
            row.extend(section if j == i else reversed(section))
        rows.append(row)
        base_visits.append([f for f, _ in groupby(f for _, f in row)])
    cells = [cell for row in rows for cell, _ in row]
    assert len(cells) == len(set(cells)) == 3*(m-2)
    assert all(len(a & b) == 3 for row in rows for (a, _), (b, _) in pairwise(row))
    # All rows traverse the base internally. Retain its first visit.
    projected = [base_visits[0], star]
    for row in base_visits[1:]:
        assert len(row) == 3 and row[1] == bottom
        projected.extend([[row[0]], [row[2]]])
    faces = [f for row in projected for f in row]
    assert len(faces) == len(set(faces)) == m+2
    assert set(faces) == {bottom, top, *sides}
    assert all(len(a & b) == 2 for row in projected for a, b in pairwise(row))
    assert len(projected) == len(rows) + 1 + ((m-2)//2 - 1)
    return len(rows), len(projected)


if __name__ == "__main__":
    for size in [4, 6, 8, 10, 20]:
        print(size, check(size))
