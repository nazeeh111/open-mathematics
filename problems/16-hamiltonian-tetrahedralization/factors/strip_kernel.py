"""Reproduce the exact strip compression on three stacked bipyramid fixtures.

Run with Python 3.10 or newer. All incidence and Hamilton cycle checks use
the standard library. Vertex labels describe abstract simplicial complexes.
"""
from collections import defaultdict
from itertools import combinations


def incidence(simplices, face_size):
    owners = defaultdict(list)
    for cell in sorted(simplices):
        for face in combinations(cell, face_size):
            owners[face].append(cell)
    return owners


def dual(owners, cells):
    graph = {cell: set() for cell in cells}
    for incident in owners.values():
        assert 1 <= len(incident) <= 2
        if len(incident) == 2:
            a, b = incident
            graph[a].add(b)
            graph[b].add(a)
    return graph


def inspect(cells):
    triangles = incidence(cells, 3)
    boundary = {f for f, incident in triangles.items() if len(incident) == 1}
    boundary_edges = incidence(boundary, 2)
    assert all(len(pair) == 2 for pair in boundary_edges.values())
    hull = dual(boundary_edges, boundary)
    interior = set(incidence(cells, 2)) - boundary_edges.keys()
    assert set(v for t in cells for v in t) == set(v for f in boundary for v in f)
    assert len(set(v for f in boundary for v in f)) - len(boundary_edges) + len(boundary) == 2
    return dual(triangles, cells), hull, interior


def runs(graph):
    """Walk maximal, nonempty degree-two runs from their branch ends."""
    seen = set()
    for branch in sorted(t for t in graph if len(graph[t]) > 2):
        for neighbor in sorted(graph[branch]):
            previous, current = branch, neighbor
            chain = []
            while len(graph[current]) == 2 and current not in seen:
                seen.add(current)
                chain.append(current)
                following, = graph[current] - {previous}
                previous, current = current, following
            if chain:
                yield branch, chain, current
    assert seen == {t for t in graph if len(graph[t]) == 2}


def compress(cells):
    graph, _, interior = inspect(cells)
    out = cells.copy()
    fresh = max(v for t in cells for v in t) + 1
    lengths = []
    for left, chain, right in runs(graph):
        length = len(chain)
        lengths.append(length)
        if length <= 3:
            continue
        axis = set.intersection(*(set(t) for t in chain))
        assert len(axis) == 2 and tuple(sorted(axis)) in interior
        start, = (set(chain[0]) & set(left)) - axis
        end, = (set(chain[-1]) & set(right)) - axis
        assert start != end
        target = 2 + length % 2
        rim = [start, *range(fresh, fresh + target - 1), end]
        fresh += target - 1
        out.difference_update(chain)
        for a, b in zip(rim, rim[1:]):
            out.add(tuple(sorted(axis | {a, b})))
    return out, sorted(lengths)


def fixture(gaps, side_lengths):
    """Pull the upper apex after stacking on separated lower facets.

    gaps gives the numbers of ordinary rim edges between stacked sectors.
    Subdivide each stacked sector's exposed rim edge into side_lengths edges.
    Its unique incident tetrahedron is split along this path. Such boundary
    edge subdivisions are realizable by placing a vertex just beyond both
    incident hull facets, close to the edge interior.
    """
    assert len(gaps) == len(side_lengths) and min(gaps + side_lengths) > 0
    n = sum(gaps) + len(gaps)
    fresh = n + 2
    cells = set()

    def add(*vertices):
        cells.add(tuple(sorted(vertices)))

    i = 0
    for gap, side in zip(gaps, side_lengths):
        a, b = 2 + i, 2 + (i + 1) % n
        stacked = fresh
        fresh += 1
        add(0, 1, stacked, a)
        add(0, 1, stacked, b)
        rim = [a, *range(fresh, fresh + side - 1), b]
        fresh += side - 1
        for u, v in zip(rim, rim[1:]):
            add(0, stacked, u, v)
        i += 1
        for j in range(i, i + gap):
            add(0, 1, 2 + j, 2 + (j + 1) % n)
        i += gap
    return cells


def cycle_witness(graph):
    start = min(graph)
    path = [start]
    unused = set(graph) - {start}

    def extend():
        if not unused:
            return start in graph[path[-1]]
        for v in sorted(graph[path[-1]] & unused):
            unused.remove(v)
            path.append(v)
            endpoints = {v, start}
            if all(len(graph[w] & (unused | endpoints)) >= 2 for w in unused) and extend():
                return True
            path.pop()
            unused.add(v)
        return False

    assert extend(), 'fixture boundary cycle missing'
    assert len(path) == len(set(path)) == len(graph)
    assert all(b in graph[a] for a, b in zip(path, path[1:] + path[:1]))


def test(gaps, sides):
    cells = fixture(gaps, sides)
    reduced, lengths = compress(cells)
    assert lengths == sorted(gaps + sides)
    before, hull, interior = inspect(cells)
    after, short_hull, short_interior = inspect(reduced)
    assert interior == short_interior and len(interior) == len(gaps) + 1
    assert {t for t in before if len(before[t]) > 2} == {t for t in after if len(after[t]) > 2}
    new_lengths = sorted(len(c) for _, c, _ in runs(after))
    assert new_lengths == sorted(n if n <= 3 else 2 + n % 2 for n in lengths)
    assert len(short_hull) <= 14 * (len(interior) - 1)
    assert compress(reduced)[0] == reduced
    cycle_witness(hull)
    cycle_witness(short_hull)
    print(f'i={len(interior)}; runs {lengths} -> {new_lengths}; '
          f'tetrahedra {len(cells)} -> {len(reduced)}; '
          f'boundary triangles {len(hull)} -> {len(short_hull)}; both cycles verified')


if __name__ == '__main__':
    test([8], [7])
    test([5, 4], [1, 6])
    test([5, 7, 9], [3, 5, 7])
