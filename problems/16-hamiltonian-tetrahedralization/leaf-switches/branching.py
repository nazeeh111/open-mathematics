"""Exact replay for the family in which a monochromatic branch is forced.

Input T is the dual of the 427th record (one-based) in B. D. McKay's
nonham44m4.pc, with sites numbered by the first directed edge of each face.
Source https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html
License https://creativecommons.org/licenses/by/4.0/
"""

from collections import Counter
from examples import stretch
from check import Sphere, components, edge_count
from detours import lifted

T = [
    (0, 1, 2), (0, 1, 3), (1, 2, 4), (0, 2, 5),
    (0, 3, 6), (1, 3, 7), (1, 4, 7), (2, 4, 8),
    (2, 5, 8), (0, 5, 6), (3, 6, 9), (3, 7, 9),
    (4, 7, 10), (4, 8, 11), (5, 8, 9), (5, 6, 9),
    (7, 9, 12), (7, 10, 13), (4, 10, 14), (4, 11, 15),
    (8, 9, 11), (9, 12, 16), (7, 12, 13), (10, 13, 17),
    (10, 14, 17), (4, 14, 18), (4, 15, 18), (11, 15, 19),
    (9, 11, 19), (9, 16, 20), (12, 13, 16), (13, 16, 17),
    (14, 17, 20), (14, 18, 21), (15, 18, 22), (15, 19, 22),
    (9, 19, 23), (9, 14, 20), (16, 17, 20), (9, 14, 21),
    (18, 21, 22), (19, 22, 23), (9, 21, 23), (21, 22, 23),
]
B = {1, 2, 6, 8, 9, 10, 12, 13, 15, 18, 19, 20, 21}
F = (8, 9, 11)


def matchings(S):
    """Generate every perfect matching of the triangle dual once."""
    near = S.dual

    def search(todo):
        if not todo:
            yield ()
            return
        u = min(todo, key=lambda x: len(near[x] & todo))
        for v in near[u] & todo:
            for tail in search(todo - {u, v}):
                yield ((u, v),) + tail

    yield from search(set(near))


def branched(S, pairs):
    """A component fails to be a tree or a simple cycle."""
    mono = {v: set() for v in S.vertices}
    for i, j in pairs:
        a, b = set(S.T[i]) & set(S.T[j])
        mono[a].add(b)
        mono[b].add(a)
    assert sum(map(len, mono.values())) == 2*len(pairs)
    for part in components(mono):
        degrees = [len(mono[v]) for v in part]
        if sum(degrees) >= 2*len(part) and max(degrees) > 2:
            return True
    return False


def test(s, expected):
    S = Sphere(*stretch((B, T, F), 22, 23, s))
    assert len(S.vertices) == s+23
    assert len(components(S.initial)) == 2
    if s == 1:
        marks = S.leaf_test((22, 23))
        assert set(marks) == {15, 18, 19, 21}
        assert sorted(map(len, components(S.initial))) == [7, 37]
        assert len(S.around[23]) == 4
        assert all(edge_count(S, j) == 12 for j in S.around[23])
    else:
        chain = [22] + list(range(24, 23+s)) + [23]
        for i in (range(s) if s % 2 else [None]):
            lifted(S, 19, 21, chain, i)
    counts = Counter()
    for matching in matchings(S):
        graph = {v: row.copy() for v, row in S.dual.items()}
        for i, j in matching:
            graph[i].remove(j)
            graph[j].remove(i)
        assert all(len(row) == 2 for row in graph.values())
        counts['all'] += 1
        if not branched(S, matching):
            counts['no branch'] += 1
        if len(components(graph)) == 1:
            counts['cycles'] += 1
            if graph[S.f] == S.initial[S.f]:
                counts['turn'] += 1
    result = (counts['all'], counts['no branch'], counts['cycles'], counts['turn'])
    print('s =', s, 'matchings, unbranched, cycles, marked cycles', result, flush=True)
    assert result == expected


if __name__ == '__main__':
    test(1, (913, 0, 0, 0))
    test(2, (1307, 64, 64, 24))
    test(3, (1994, 0, 0, 0))
    test(5, (4823, 0, 0, 0))
