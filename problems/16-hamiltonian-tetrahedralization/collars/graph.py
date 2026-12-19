"""Two layers of a properly edge-coloured simple cubic graph.

The graph has labels 0,...,n-1. G[v] gives v's neighbours on A, B, C.
Outer labels are unchanged, inner labels increase by n. A patch at v
can use the A or B edge, or the edge into the core, numbered 0,1,2.
A forbidden set removes individual unordered pairs of these local ports.
"""

from itertools import combinations


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def components(nodes, edges):
    group = {u: u for u in nodes}
    size = {u: 1 for u in nodes}

    def root(x):
        while x != group[x]:
            group[x] = group[group[x]]
            x = group[x]
        return x

    def join(x, y):
        a, b = root(x), root(y)
        if a == b:
            return False
        if size[a] < size[b]:
            a, b = b, a
        group[b] = a
        size[a] += size[b]
        return True

    for a, b in edges:
        join(a, b)
    return root, join


def order(V, E):
    near = {v: [] for v in V}
    for a, b in E:
        near[a].append(b)
        near[b].append(a)
    assert all(len(r) == 2 for r in near.values())
    path = [min(V)]
    prev, now = path[0], min(near[path[0]])
    while now != path[0]:
        path.append(now)
        a, b = near[now]
        prev, now = now, a if b == prev else b
    assert len(path) == len(V) and set(path) == set(V)
    return path


def system(G, S):
    """Return vertices, fixed edges, switches, and the three ports at each O."""
    S = set(S)
    n = len(G)
    U = set(range(n))-S
    assert U and len(S)+len(U) == n
    assert all(len(set(row)) == len(row) == 3 and
               all(v != w and 0 <= w < n and G[w][i] == v
                   for i, w in enumerate(row)) for v, row in enumerate(G))
    assert all(len(set(G[s]) & S) == 2 for s in S)
    root, _ = components(U, ((v, w) for v in U for w in G[v] if w in U))
    assert len(set(map(root, U))) == 1
    V = set(range(n)) | {n+v for v in U}
    E, boxes, ports = set(), {}, {}
    for v, (a, b, c) in enumerate(G):
        if v in U:
            u = v
        else:
            u, = set(G[v]) & U
        ports[v] = (a, b, u+n)
        if v in U and a in U:
            if v < a:
                boxes[v] = (((v, a), (n+v, n+a)),
                            ((v, n+v), (a, n+a)))
        else:
            E.add(edge(v, a))
        if v in U or b in U:
            E.add(edge(v, b))
        if v in U and c in U:
            E.add(edge(n+v, n+c))
        if v in S and u != b:
            E.add(edge(v, n+u))
    return V, E, boxes, ports


def restrict(V, E, boxes, ports, forbidden):
    """Forbidden triples (v,i,j) have i<j. Return available switches or None."""
    E = set(E)
    free = {}
    for v, pair in boxes.items():
        a, b = pair[0][0]
        horizontal = not any((x, 0, 1) in forbidden for x in (a, b))
        vertical = not any((x, 1, 2) in forbidden for x in (a, b))
        if not horizontal and not vertical:
            return None
        if horizontal and vertical:
            free[v] = pair
        else:
            E.update(pair[int(vertical)])
    for v, i, j in forbidden:
        assert v in ports and 0 <= i < j <= 2
        if edge(v, ports[v][i]) in E and edge(v, ports[v][j]) in E:
            return None
    return V, E, free


def choose(V, E, boxes):
    """Resolve the switches by joining components along a spanning tree."""
    E = set(E)
    for a, b in boxes.values():
        E.update(a)
    root, join = components(V, E)
    for a, b in boxes.values():
        if join(*b[0]):
            E.difference_update(a)
            E.update(b)
    if len(set(map(root, V))) != 1:
        return None
    return order(V, E)


def cycle(G, S, forbidden=frozenset()):
    V, E, moves, ports = system(G, S)
    choices = restrict(V, E, moves, ports, forbidden)
    if choices is None:
        return None
    walk = choose(*choices)
    if not forbidden:
        assert walk
    return walk


def pairs(G, S, walk):
    """Read and check every step directly in the graph described in the paper."""
    n = len(G)
    U = set(range(n))-set(S)
    assert len(walk) == len(set(walk)) == n+len(U)
    assert set(walk) == set(range(n)) | {n+u for u in U}
    active = {}
    for i, v in enumerate(walk):
        if v >= n:
            for w in (walk[i-1], walk[(i+1) % len(walk)]):
                if w >= n:
                    assert w-n in G[v-n]
            continue
        owner = v if v in U else next(k for k in G[v] if k in U)
        P = (G[v][0], G[v][1], owner+n)
        active[v] = (P.index(walk[i-1]), P.index(walk[(i+1) % len(walk)]))
    return active


def from_facets(facets, colors):
    """A four-colouring of triangulated boundary vertices gives edge colours."""
    incident = {}
    G = [[None]*3 for _ in facets]
    for v, t in enumerate(facets):
        for x, y in combinations(sorted(t), 2):
            c = (colors[x] ^ colors[y])-1
            assert 0 <= c < 3
            if (x, y) not in incident:
                incident[x, y] = v
            else:
                w = incident[x, y]
                assert G[w][c] is None and G[v][c] is None
                G[v][c], G[w][c] = w, v
    assert all(None not in t for t in G)
    return G


if __name__ == '__main__':
    T = list(combinations(range(4), 3))
    G = from_facets(T, range(4))
    S = {v for v, t in enumerate(T) if 0 in t}
    walk = cycle(G, S)
    print(walk, pairs(G, S, walk))
