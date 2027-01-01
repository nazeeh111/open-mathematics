"""Construct the unbounded family and check the 17-site member directly.

The fixed integers were obtained by applying the harmonic drawing routine
from bent-layers/coordinates.py at revision cd873ee1, with scale 1000.
The checks below use only these integers and the declared face incidences.
"""
from collections import Counter, defaultdict
from itertools import combinations


def sphere(m):
    assert m >= 1
    rim = list(range(5))
    faces = []
    for i in range(5):
        j = (i + 1) % 5
        faces.extend([(i, j, 5+i), (j, 5+i, 5+j), (5+i, 5+j, 10)])
    for k in range(5*m):
        i = k % 5
        a, v, b = rim[i-1], rim[i], rim[(i+1) % 5]
        y = 11 + k
        faces.extend([(a, v, y), (v, b, y)])
        rim[i] = y
    faces.append((rim[-1], rim[0], rim[1]))
    rim.pop(0)
    q = 11 + 5*m
    faces.extend((q, u, v) for u, v in zip(rim, rim[1:] + rim[:1]))
    return faces, rim, q


def structural(m):
    faces, ring, q = sphere(m)
    edges = Counter(e for f in faces for e in combinations(sorted(f), 2))
    assert set(edges.values()) == {2}
    graph = defaultdict(set)
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    assert len(graph) == 5*m + 12 and graph[q] == set(ring)
    tri = {frozenset(f) for f in faces}
    assert len(tri) == 2*len(graph) - 4
    for i, j in edges:
        both = graph[i] & graph[j]
        assert len(both) == 2
        assert all(frozenset((i,j,k)) in tri for k in both)
    squares = set()
    for v in graph:
        for a, b in combinations(graph[v], 2):
            if a in graph[b]:
                continue
            for w in graph[a] & graph[b]:
                if w != v and w not in graph[v]:
                    squares.add(frozenset((v,a,w,b)))
    assert squares == {frozenset(ring)}
    dist, todo = {10: 0}, [10]
    for u in todo:
        for v in graph[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                todo.append(v)
    assert dist[q] == m+3
    assert len(dist) == 5*m+12


points = [
    (0, 0, 0), (1000, 0, 0), (565, 233, -130), (433, 263, -152),
    (336, 218, -151), (0, 1000, 0), (450, 419, -119), (411, 355, -147),
    (329, 352, -155), (188, 416, -140), (276, 508, -136), (479, 109, -109),
    (588, 152, -118), (509, 209, -138), (451, 210, -144), (472, 175, -135),
    (505, 187, -135),
]


def det(a, b, c, d):
    u, v, w = [tuple(x-y for x, y in zip(points[t], points[a])) for t in (b, c, d)]
    return sum(u[j]*(v[j-2]*w[j-1] - v[j-1]*w[j-2]) for j in range(3))


def actual():
    faces, rim, q = sphere(1)
    hull = set()
    for f in combinations(range(17), 3):
        values = [det(*f, j) for j in range(17)]
        if min(values) < 0 < max(values):
            continue
        on = frozenset(j for j, v in enumerate(values) if not v)
        assert on == frozenset(f)
        hull.add(on)
    assert hull == set(map(frozenset, faces))
    cells = {i: frozenset((*t, q)) for i, t in enumerate(faces) if q not in t}
    ports = [frozenset(t) for t in faces if q in t]

    def check(mesh, request, paths):
        inc = Counter(t for c in mesh.values() for t in combinations(sorted(c), 3))
        assert set(inc.values()) == {1, 2}
        assert {frozenset(t) for t in inc if inc[t] == 1} == hull
        assert all(det(*c) for c in mesh.values())
        assert sum(abs(det(*c)) for c in mesh.values()) == 229916683
        assert Counter(k for row in paths for k in row) == Counter(mesh.keys())
        assert 2*len(paths) == len(request)
        for j, row in enumerate(paths):
            assert ports[int(request[2*j])] < mesh[row[0]]
            assert ports[int(request[2*j+1])] < mesh[row[-1]]
            assert all(len(mesh[u] & mesh[v]) == 3 for u, v in zip(row, row[1:]))

    old = {
        '02': [
            [19, 18, 3, 1, 0, 13, 14, 2, 5, 4, 6, 20, 21, 22, 9, 7, 8, 11, 10, 12, 15, 16, 17, 25, 24, 23],
        ],
        '03': [
            [19, 18, 3, 1, 0, 13, 12, 10, 9, 7, 8, 11, 14, 2, 5, 4, 6, 20, 21, 22, 23, 24, 15, 16, 17, 25],
        ],
        '12': [
            [21, 20, 19, 18, 3, 1, 0, 16, 17, 25, 24, 15, 12, 13, 14, 2, 5, 4, 6, 7, 8, 11, 10, 9, 22, 23],
        ],
        '13': [
            [21, 20, 19, 18, 17, 16, 15, 12, 10, 11, 8, 5, 2, 14, 13, 0, 1, 3, 4, 6, 7, 9, 22, 23, 24, 25],
        ],
        '23': [
            [23, 22, 21, 20, 19, 18, 17, 16, 0, 1, 3, 4, 6, 7, 9, 10, 11, 8, 5, 2, 14, 13, 12, 15, 24, 25],
        ],
        '0123': [
            [19, 20, 6, 4, 3, 18, 17, 16, 15, 12, 10, 11, 14, 13, 0, 1, 2, 5, 8, 7, 9, 22, 21],
            [23, 24, 25],
        ],
        '0312': [
            [19, 18, 17, 16, 0, 1, 3, 4, 5, 2, 14, 13, 12, 15, 24, 25],
            [21, 20, 6, 7, 8, 11, 10, 9, 22, 23],
        ],
    }
    assert set(old) == {'02','03','12','13','23','0123','0312'}
    for req, paths in old.items():
        check(cells, req, paths)

    # All paths between these prescribed owners in the unchanged cone.
    assert all(ports[k] < cells[j] for k, j in enumerate((19, 21, 23, 25)))
    adj = {u: [v for v in cells if len(cells[u] & cells[v]) == 3] for u in cells}
    calls = 0

    def dfs(u, used):
        nonlocal calls
        calls += 1
        if u == 21:
            return len(used) == len(cells)
        return any(dfs(v, used | {v}) for v in adj[u] if v not in used)

    assert not dfs(19, {19}) and calls == 21369

    # The projected segments 5--6 and 1--10 cross in their interiors.
    assert det(q, 5, 6, 1) * det(q, 5, 6, 10) < 0
    assert det(q, 1, 10, 5) * det(q, 1, 10, 6) < 0
    assert cells[1] == {q,1,5,6} and cells[2] == {q,5,6,10}
    replacement = {i: t for i, t in cells.items() if i not in (1,2)}
    replacement.update({26: frozenset((q,6,1,10)), 27: frozenset((5,6,1,10)),
                        28: frozenset((q,5,1,10))})
    row = [19,18,3,26,27,28,0,13,14,11,10,12,15,16,17,25,24,23,22,9,7,8,5,4,6,20,21]
    check(replacement, '01', [row])
    print("17 sites, 30 strict facets and all eight requests checked")
    print("No 01 in the 26-cell cone after", calls, "prefixes")
    print("One exchange gives 01, 27 cells, sixfold volume 229916683")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    for m in [*range(1, 21), 50, 100, 200]:
        structural(m)
    print("23 members, through 1012 sites")
    actual()
