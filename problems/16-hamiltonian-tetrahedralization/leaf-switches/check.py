"""Exact checks for the examples in the contour-leaves preprint."""

from collections import defaultdict, Counter
from itertools import combinations, permutations
from examples import small, family, double, SMALL, HIGH

if not __debug__:
    raise SystemExit('Please run without -O. Checks use Python assertions.')


def edge(a, b):
    return tuple(sorted((a, b)))


def components(graph):
    seen = set()
    parts = []
    for v in graph:
        if v in seen:
            continue
        group = {v}
        todo = [v]
        for x in todo:
            for u in graph[x]:
                if u not in group:
                    group.add(u)
                    todo.append(u)
        parts.append(group)
        seen.update(group)
    return parts


class Sphere:
    def __init__(self, blue, T, F):
        self.blue = set(blue)
        self.T = [tuple(sorted(t)) for t in T]
        self.index = {t: i for i, t in enumerate(self.T)}
        self.F = tuple(sorted(F))
        self.f = self.index[self.F]
        self.rim = set(self.F)
        self.vertices = set().union(*map(set, self.T))
        self.adj = {v: set() for v in self.vertices}
        self.around = {v: set() for v in self.vertices}
        self.owners = defaultdict(list)
        assert len(self.index) == len(T) == 2 * len(self.vertices) - 4
        for i, t in enumerate(self.T):
            assert len(set(t)) == 3
            for v in t:
                self.around[v].add(i)
            for a, b in combinations(t, 2):
                self.adj[a].add(b)
                self.adj[b].add(a)
                self.owners[a, b].append(i)
        self.dual = {i: set() for i in range(len(T))}
        for (a, b), pair in self.owners.items():
            i, j = pair
            self.dual[i].add(j)
            self.dual[j].add(i)
            assert len(self.adj[a] & self.adj[b]) == 2
        assert len(components(self.adj)) == 1
        assert len(components(self.dual)) == 1
        assert min(map(len, self.adj.values())) >= 4
        for v in self.vertices:
            link = {i: self.adj[i] & self.adj[v] for i in self.adj[v]}
            assert all(len(x) == 2 for x in link.values())
            assert len(components(link)) == 1
        self.initial, self.missed = self.arcs(self.blue)
        assert not self.missed
        self.turn = {e for e in combinations(self.F, 2)
                     if len(set(e) & self.blue) == 1}
        assert len(self.turn) == 2

    def arcs(self, blue):
        graph = defaultdict(set)
        for (a, b), (i, j) in self.owners.items():
            if (a in blue) != (b in blue):
                graph[i].add(j)
                graph[j].add(i)
        assert all(len(x) == 2 for x in graph.values())
        return graph, set(self.dual) - set(graph)

    def leaf_test(self, leaves):
        """Use all five-valent links of the unique pair of contours."""
        parts = components(self.initial)
        assert len(parts) == 2
        marks = {}
        H = defaultdict(set)
        for v in self.vertices - self.rim:
            star = self.around[v]
            if len(star) != 5 or any(not (star & P) for P in parts):
                continue
            same = [x for x in self.adj[v] if (x in self.blue) == (v in self.blue)]
            assert len(same) == 2
            i, = [j for j in star if not set(self.T[j]) & set(same)]
            a, b = sorted(set(self.T[i]) - {v})
            marks[v] = (i, (a, b))
            H[a].add(b)
            H[b].add(a)
        forest = []
        for U in components(H):
            e = sum(len(H[x]) for x in U) // 2
            if not (U & self.rim) and e == len(U) - 1:
                forest.append(U)
        assert len(forest) == 1
        slots = []
        for y in leaves:
            assert y not in self.rim
            x, = [v for v in self.adj[y] if (v in self.blue) == (y in self.blue)]
            assert x in H[y]
            middle = self.adj[y] - {x} - self.adj[x]
            dependencies = set()
            for v in middle - self.rim:
                assert v in marks
                dependencies.update(marks[v][1])
            slots.append({(j, role) for j, U in enumerate(forest)
                          for role, S in enumerate(({y}, dependencies))
                          if U & S})
        assert slots == [{(0, 0)}, {(0, 0)}]
        return marks


def determinant(a, b, c):
    return sum(a[i] * (b[i-2] * c[i-1] - b[i-1] * c[i-2])
               for i in range(3))


def volume(P, I):
    a, b, c, d = (P[i] for i in I)
    return determinant(*[tuple(x - y for x, y in zip(w, d))
                         for w in (a, b, c)])


def supports(P, V):
    result = set()
    for t in combinations(V, 3):
        tests = [volume(P, (*t, x)) for x in V if x not in t]
        assert 0 not in tests
        if min(tests) > 0 or max(tests) < 0:
            result.add(tuple(sorted(t)))
    return result


def signs_and_hulls(S, sites):
    p = len(sites)
    assert all(z > 0 for _, _, z in sites)
    P = sites + [(0, 0, 0)]
    assert S.vertices == set(range(p))
    assert supports(P, range(p)) == set(S.T)
    outer = set(S.T) - {S.F}
    outer.update((*e, p) for e in combinations(S.F, 2))
    assert supports(P, range(p+1)) == outer
    free, charged = set(), {}
    for e, pair in S.owners.items():
        if S.f in pair:
            continue
        a, b = e
        c, d = (next(iter(set(S.T[i]) - set(e))) for i in pair)
        u, v = (determinant(P[c], P[d], P[i]) for i in e)
        assert u and v
        if u*v < 0:
            free.add(e)
        else:
            # The line cd meets the extension beyond the nearer endpoint,
            # measured using the normalized projection to height one.
            assert abs(u)*P[b][2] != abs(v)*P[a][2]
            charged[e] = a if abs(u)*P[b][2] < abs(v)*P[a][2] else b
            assert charged[e] not in S.rim
    for v in S.vertices:
        out = [next(x for x in e if x != v)
               for e, a in charged.items() if a == v]
        assert len(out) <= 2
        if len(out) == 2:
            assert tuple(sorted((v, *out))) in S.index
    return P, outer, free, charged


def edge_count(S, miss=None):
    """Count cycles by the matching on residual degree-three nodes."""
    if miss == S.f:
        return 0
    graph = {v: N - {miss} for v, N in S.dual.items() if v != miss}
    if not S.initial[S.f] <= graph[S.f]:
        return 0
    todo = {v for v, near in graph.items() if len(near) == 3}
    assert all(len(near) in (2, 3) for near in graph.values())

    def search(U):
        if not U:
            return int(len(components(graph)) == 1 and graph[S.f] == S.initial[S.f])
        i = min(U, key=lambda v: len(U & graph[v]))
        total = 0
        for j in U & graph[i]:
            graph[i].remove(j)
            graph[j].remove(i)
            total += search(U - {i, j})
            graph[i].add(j)
            graph[j].add(i)
        return total

    return search(todo)


def count(S, free):
    """Independently count the prescribed cycles by fixed-rim colorings."""
    off = sorted(S.vertices - S.rim)
    first = S.rim & S.blue
    H = Counter()
    for M in range(1 << len(off)):
        blue = first | {x for i, x in enumerate(off) if M >> i & 1}
        graph, miss = S.arcs(blue)
        if not miss:
            H['factors'] += 1
        if len(miss) <= 1 and len(components(graph)) == 1:
            H[next(iter(miss), None)] += 1
    assert H[None] == edge_count(S)
    for t in S.dual:
        assert H[t] == edge_count(S, t)
    eligible = {i for e in free for i in S.owners[e]}
    return H['factors'], H[None], sum(H[i] for i in eligible)


def assert_path(path, contacts):
    assert all(len(s & t) == 3 for s, t in zip(path, path[1:]))
    assert contacts[0] < path[0] and contacts[1] < path[-1]


def audit_mesh(mesh, P, outer, size):
    assert len(mesh) == len(set(mesh))
    areas = Counter(f for c in mesh for f in combinations(sorted(c), 3))
    assert set(areas.values()) <= {1, 2}
    assert {f for f, k in areas.items() if k == 1} == outer
    volumes = [abs(volume(P, C)) for C in mesh]
    assert min(volumes) > 0 and sum(volumes) == size


def flip(P, face, path, mesh, contacts):
    old, = [c for c in path if face < c]
    extra, = [c for c in mesh if face < c and c != old]
    assert extra not in path
    u, = old - face
    v, = extra - face
    a, b, c = sorted(face)
    assert volume(P, (a, b, c, u)) * volume(P, (a, b, c, v)) < 0
    around = [volume(P, (u, v, s, t)) for s, t in ((a, b), (b, c), (c, a))]
    assert min(around) > 0 or max(around) < 0
    new = [frozenset((u, v, s, t)) for s, t in combinations(face, 2)]
    assert not (set(new) & mesh)
    mesh.difference_update((old, extra))
    mesh.update(new)
    i = path.index(old)
    left = path[i-1] & old if i else contacts[0]
    right = path[i+1] & old if i+1 < len(path) else contacts[1]
    order, = [perm for perm in permutations(new) if left < perm[0] and right < perm[-1]]
    path[i:i+1] = order
    assert_path(path, contacts)


def verify(name, D, sites, leaves, b, y, fan):
    S = Sphere(*D)
    marks = S.leaf_test(leaves)
    P, outer, free, charged = signs_and_hulls(S, sites)
    p = len(sites)
    assert b in marks
    assert charged[marks[b][1]] == y
    assert fan[0] == b and set(fan) == S.adj[y] - set(marks[b][1])
    assert all(edge(y, i) in free for i in fan[1:-1])
    for v, (i, _) in marks.items():
        graph, miss = S.arcs(S.blue ^ {v})
        assert len(components(graph)) == 1 and miss == {i}
        assert not (set(combinations(S.T[i], 2)) & free)
    totals = count(S, free)
    print(name, 'eligible sites', sorted(marks))
    print('factors, Hamilton cycles, feasible one-omission cycles', totals)
    blue = S.blue ^ {y, b}
    graph, miss = S.arcs(blue)
    assert len(components(graph)) == 1
    expected = [tuple(sorted((y, j, k))) for j, k in zip(fan[1:], fan[2:])]
    assert {S.T[i] for i in miss} == set(expected)
    path = []
    last = S.f
    i = min(graph[S.f])
    while i != S.f:
        path.append(frozenset((*S.T[i], p)))
        last, i = i, next(iter(graph[i] - {last}))
    contacts = [frozenset(set(S.F) & t | {p}) for t in (path[0], path[-1])]
    assert {tuple(sorted(t - {p})) for t in contacts} == S.turn
    assert_path(path, contacts)
    mesh = {frozenset((*t, p)) for t in S.T if t != S.F}
    size = sum(abs(volume(P, c)) for c in mesh)
    audit_mesh(mesh, P, outer, size)
    for j in fan[1:-1]:
        flip(P, {p, y, j}, path, mesh, contacts)
        audit_mesh(mesh, P, outer, size)
    assert len(path) == len(mesh) and set(path) == mesh
    print('omissions', expected, 'flips', [(y, j) for j in fan[1:-1]])
    print('path', [tuple(sorted(t)) for t in path])
    return totals


def structural():
    for m in range(3, 31):
        S = Sphere(*family(m))
        assert len(S.vertices) == 2*m+8
        assert len(S.adj[0]) == m+3
        sites = S.leaf_test((m+5, m+6))
        assert set(sites) == set(range(3, m+5))
    print('family m = 3,...,30 passed')
    for k in range(4, 17):
        blue, T = double(k)
        for F in T:
            S = Sphere(blue, T, F)
            assert len(components(S.initial)) == 3
            choices = [(x, y) for x in range(k) for y in S.adj[x]
                       if k <= y < 2*k and not S.rim & {x, y}]
            assert choices
            for x, y in choices:
                arc, M = S.arcs(S.blue ^ {x, y})
                assert not M and len(components(arc)) == 1
    print('two rings k = 4,...,16, every opening and every eligible pair passed')


if __name__ == '__main__':
    structural()
    assert verify('small', small(), SMALL, (6, 7), 3, 6, (3, 4, 5, 0)) == (7, 0, 12)
    assert verify('high', family(4), HIGH, (9, 10), 7, 9, (7, 8, 0)) == (30, 8, 26)
