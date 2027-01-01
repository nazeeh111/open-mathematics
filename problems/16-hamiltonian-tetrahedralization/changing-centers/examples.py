"""Exact combinatorial tests of the family and the exceptional opening."""
from collections import defaultdict, Counter, deque
from itertools import combinations


def piece(s):
    # 0 is the pole, 1..k are a_i, k+1..2k are b_i.
    k = 2*s + 2
    def a(i):
        return i % k + 1
    def b(i):
        return k + a(i)
    T = []
    for i in range(k):
        T.extend([(0, a(i), a(i+1)), (a(i), a(i+1), b(i)),
                  (b(i-1), b(i), a(i))])
    Q = [(b(i-1), b(i), b(-i-3), b(-i-2)) for i in range(s)]
    assert set(Q[0]).isdisjoint(Q[-1])
    return T, Q


def close(T, Q):
    U = list(T)
    q = max(v for f in T+Q for v in f)
    for face in Q:
        q += 1
        U += [(x, y, q) for x, y in zip(face, face[1:]+face[:1])]
    return U


def chain(s, length):
    triangles, slots, poles = [], [], []
    pending = None
    nxt = 0
    for _ in range(length):
        T, Q = piece(s)
        names = dict(zip(Q[0], reversed(pending))) if pending else {}
        def translate(f):
            nonlocal nxt
            for x in f:
                if x not in names:
                    names[x] = nxt
                    nxt += 1
            return tuple(names[x] for x in f)
        triangles.extend(map(translate, T))
        slots.extend(map(translate, Q[1 if pending else 0:-1]))
        poles.append(names[0])
        pending = translate(Q[-1])
    slots.append(pending)
    return close(triangles, slots), poles


def incidence(faces):
    graph = defaultdict(set)
    edges = Counter()
    listed = set()
    for f in faces:
        assert len(f) in (3, 4) and len(set(f)) == len(f)
        assert frozenset(f) not in listed
        listed.add(frozenset(f))
        for x, y in zip(f, f[1:]+f[:1]):
            graph[x].add(y)
            graph[y].add(x)
            edges[tuple(sorted((x, y)))] += 1
    assert set(edges.values()) == {2}
    assert len(graph) - len(edges) + len(faces) == 2
    for x in graph:
        for y in graph[x]:
            for z in graph[x] & graph[y]:
                assert frozenset((x, y, z)) in listed
    return graph, listed


def distance(graph, p):
    dist = {p: 0}
    q = deque([p])
    while q:
        v = q.popleft()
        for u in graph[v]:
            if u not in dist:
                dist[u] = dist[v]+1
                q.append(u)
    assert len(dist) == len(graph)
    return dist


def check(s):
    T, Q = piece(s)
    g, listed = incidence(T+Q)
    for x, z in combinations(g, 2):
        if z in g[x]:
            continue
        for y, w in combinations(g[x] & g[z], 2):
            if w not in g[y]:
                assert frozenset((x, y, z, w)) in listed
    full, _ = incidence(close(T, Q))
    dist = distance(full, 0)
    assert max(dist[v] for v in g) == 2
    assert min(len(full[v]) for v in g) >= 5
    U = set(g) - set(Q[0])
    e = sum(len(g[v] & U) for v in U)//2
    q = sum(len(g[v] - U) for v in U)
    assert e == 11*s-5 and q == 10
    assert 12*e + 7*q > 25*len(U)+2
    return e, q


def antiprism():
    # The exceptional chain has eight ordinary triangles in a ring.
    # Odd sites have contacts on the central square, even ones outside.
    # Select a disjoint cover on the square first, then the ring edges.
    F = {((i, j),) for i, j in combinations(range(4), 2)}
    F |= {((0, 1), (2, 3)), ((0, 3), (1, 2))}
    seen = set()
    for pairs in F:
        for mask in range(1 << 8):
            adj = [set() for _ in range(8)]
            for a, b in pairs:
                adj[2*a+1].add(2*b+1)
                adj[2*b+1].add(2*a+1)
            for i in range(8):
                if mask >> i & 1:
                    adj[i].add((i+1) % 8)
                    adj[(i+1) % 8].add(i)
            if any(len(n) not in ((2,) if i%2 else (1, 2)) for i, n in enumerate(adj)):
                continue
            todo = set(range(8))
            out = []
            for i in range(0, 8, 2):
                if i not in todo or len(adj[i]) != 1:
                    continue
                z = i
                todo.remove(z)
                while adj[z] & todo:
                    z = next(iter(adj[z] & todo))
                    todo.remove(z)
                out.append((i//2, z//2))
            if not todo:
                seen.add(tuple(out))
    assert seen == F


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    antiprism()
    print('Square antiprism: all eight requests')
    for s in (3, 4, 7, 12):
        check(s)
        faces, poles = chain(s, 12)
        g, _ = incidence(faces)
        d = distance(g, poles[0])[poles[-1]]
        assert d >= 12
        print('s =', s, 'vertices', len(g), 'pole distance', d)
