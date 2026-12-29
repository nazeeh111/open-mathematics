"""Checks for Retaining tetrahedra at a prescribed opening.

Python 3.10 or later, standard library only. Run with assertions enabled.
Local enumeration uses the displayed triples and requires no graph files.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def triples(text):
    return tuple(frozenset(int(x, 16) for x in t) for t in text.split())


S = triples("456 457 568 469 47a 357 358 68b 69b 49a 07a 037 238 28b 19b 19a 01a 12b")
B = triples("014 034 145 156 167 127 348 238 459 489 56a 59a 67b 27b 6ab 28c 89c 9ac 2bc abc")
D = tuple(frozenset((x+2) % 4 if x < 4 else x for x in t) for t in B)
R = triples("234 035 345 016 126 246 056 456")
XS = frozenset((0, 1, 2, 3, 5, 8, 9, 10, 13, 15))
XB = frozenset((2, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19))
XR = frozenset((0, 1, 3))
MARKS = {S: XS, B: XB, D: XB, R: XR}
RIM = ((0, 1), (1, 2), (2, 3), (0, 3))
HS = frozenset((0, 1, 2, 3, 8, 9, 10, 13))
H02 = frozenset((5, 10, 11, 12, 16, 19))
H23 = frozenset((5, 6, 8, 10, 12, 17, 19))
ROOT_TURNS = {2: {(0, 2), (3, 1)}, 5: {(3, 2)}, 6: {(3, 2)}}


def check(condition):
    if not condition:
        raise ValueError("invalid data")


def flood(graph, start, allowed):
    seen = {start}
    stack = [start]
    while stack:
        for w in graph[stack.pop()]:
            if w in allowed and w not in seen:
                stack.append(w)
                seen.add(w)
    return seen


def forest(graph, subset):
    left = set(subset)
    while left:
        part = flood(graph, next(iter(left)), left)
        assert sum(len(graph[i] & part) for i in part) == 2*len(part)-2
        left -= part


def edge(a, b):
    return (min(a, b), max(a, b))


class Map:
    def __init__(self, triangles, disk=True):
        self.t = tuple(triangles)
        assert all(len(t) == 3 for t in self.t) and len(set(self.t)) == len(self.t)
        self.nodes = frozenset(range(len(self.t)))
        self.sites = set().union(*self.t)
        assert self.sites == set(range(len(self.sites)))
        self.adj = [set() for _ in self.t]
        self.edges = {}
        self.nb = [set() for _ in self.sites]
        for i, t in enumerate(self.t):
            for u, v in combinations(sorted(t), 2):
                self.edges.setdefault((u, v), []).append(i)
                self.nb[u].add(v)
                self.nb[v].add(u)
        rim = set(RIM) if disk else set()
        for e, pair in self.edges.items():
            assert len(pair) == (1 if e in rim else 2)
            if len(pair) == 2:
                i, j = pair
                self.adj[i].add(j)
                self.adj[j].add(i)
        assert len(self.sites)-len(self.edges)+len(self.t) == (1 if disk else 2)
        assert flood(self.adj, 0, self.nodes) == self.nodes
        if disk:
            self.ports = [self.edges[e][0] for e in RIM]
            assert (0, 2) not in self.edges and (1, 3) not in self.edges
        faces = set(self.t)
        for v, nb in enumerate(self.nb):
            # Each link is a circle or a rim path, and there are no extra triangles.
            link = {u: set() for u in nb}
            for u, w in combinations(nb, 2):
                if u in self.nb[w]:
                    assert frozenset((v, u, w)) in faces
                    link[u].add(w)
                    link[w].add(u)
            assert flood(link, next(iter(nb)), nb) == nb
            assert all(len(link[u]) == (1 if edge(u, v) in rim else 2) for u in nb)

    def paths(self, start, end, left):
        # With end=None this is a spanning path with the far end free.
        rest = left - {start}
        if start == end or (not rest and end is None):
            yield (start,)
            return
        for j in sorted(self.adj[start] & rest):
            for tail in self.paths(j, end, rest):
                yield (start,)+tail

    @lru_cache(None)
    def single(self, a, b):
        return tuple(self.paths(self.ports[a], self.ports[b], self.nodes))

    def double(self, a, b, c, d):
        for first in self.single(a, b):
            rest = self.nodes - set(first)
            if {self.ports[c], self.ports[d]} <= rest:
                for second in self.paths(self.ports[c], self.ports[d], rest):
                    yield first, second

    def terminal(self, a, b, c):
        for first in self.single(a, b):
            rest = self.nodes - set(first)
            if self.ports[c] in rest:
                for second in self.paths(self.ports[c], None, rest):
                    yield first, second


@lru_cache(None)
def disk(t):
    return Map(t)


def middle_holes(t, i, j):
    original = tuple(sorted(((i+2) % 4, (j+2) % 4))) if t == D else (i, j)
    return {(0, 2): H02, (2, 3): H23}.get(original, frozenset())


def local():
    for t, expected in ((S, [16, 17, 12, 11]), (B, [0, 5, 7, 1]),
                        (D, [7, 1, 0, 5]), (R, [3, 4, 0, 1])):
        g = disk(t)
        assert g.ports == expected
        x = MARKS[t]
        forest(g.adj, x)
        forest(g.adj, g.nodes-x)
        if t == S:
            for i, j in combinations(g.ports, 2):
                assert not g.adj[i] & {j}
                assert j not in flood(g.adj, i, g.nodes-x)
            assert not set(g.ports) & x
        if t in (B, D):
            for v in (7, 10):
                spokes = [set(g.edges[edge(v, u)]) for u in g.nb[v]]
                assert len(spokes) == (4 if v == 7 else 5)
                assert all(z & H02 and z & H23 for z in spokes)
            assert 10 not in g.nb[7]
            for q in ((0, 2, 3), (0, 1, 2)):
                assert next(g.terminal(*q), None) is not None

        turns = {i: set() for i in (2, 5, 6)}
        deleted = set()
        for i, j in combinations(range(4), 2):
            if t == R and j == 3 and i in (1, 2):
                i, j = j, i
            paths = list(g.single(i, j))
            omissions = [g.nodes-set(p) for p in paths]
            if t in (B, D):
                holes = middle_holes(t, i, j)
                if holes:
                    assert not any(m.isdisjoint(x) for m in omissions)
                    assert {next(iter(m)) for m in omissions if len(m) == 1} == holes
                    assert len(paths) == 207
                else:
                    assert frozenset() in omissions
            if t == S and (i, j) in ((0, 2), (1, 3), (0, 3), (1, 2)):
                assert frozenset() in omissions
            if t == S and (i, j) in ((0, 1), (2, 3)):
                assert frozenset() not in omissions
            if t == R and i in (0, 3) and j in (1, 2):
                for p, m in zip(paths, omissions):
                    if m == {7}:
                        deleted.add((i, j))
                    if not m:
                        h = p.index(7)
                        unused, = g.adj[7] - {p[h-1], p[h+1]}
                        turns[unused].add((i, j))
        pairs = list(g.double(0, 1, 2, 3))
        spanning = [(a, b) for a, b in pairs if len(a+b) == len(t)]
        if t == S:
            assert len(pairs) == 84
            assert not any(x <= set(a+b) for a, b in pairs)
            assert {next(iter(g.nodes-set(a+b))) for a, b in pairs if len(a+b) == 17} == HS
            assert not HS & set(g.ports)
            assert len(g.nb[4]) == 5
            assert all(set(g.edges[edge(4, u)]) & HS for u in g.nb[4])
        if t in (B, D):
            assert len(spanning) == 6
        if t == R:
            assert spanning == [((3, 6, 7, 5, 4), (0, 2, 1))]
            assert turns == ROOT_TURNS and deleted == {(0, 1)}
        print("ports", *g.ports, "triangles", len(t), "local checks passed")


def strip(r):
    chain = [0]+list(range(4, r+3))+[2]
    return tuple(frozenset((v, a, b)) for a, b in zip(chain, chain[1:]) for v in (1, 3))


class Sphere(Map):
    def __init__(self, k, r):
        assert k >= 2 and r >= 1
        self.k, self.r = k, r
        sectors = [S, B, D, S]*k + [R, strip(r)]
        m = len(sectors)
        self.starts, self.maps = [], []
        self.red = set()
        cells = []
        fresh = m+2
        for j, t in enumerate(sectors):
            self.starts.append(len(cells))
            # The shared sites are 0,1. The joints have labels 2,...,m+1.
            names = [j+2, 0, 2+(j+1) % m, 1] + list(range(fresh, fresh+len(t)//2-1))
            self.maps.append(names)
            fresh += len(t)//2-1
            if j < m-1:
                if t == R:
                    self.opening = len(cells)+7
                self.red.update(len(cells)+i for i in MARKS[t])
            else:
                self.red.update(len(cells)+2*i for i in range(r)
                                if i % 2 == 1 or i >= 8*k-3)
            cells.extend(frozenset(names[i] for i in q) for q in t)
        super().__init__(cells, False)
        assert len(cells) == 76*k+8+2*r and len(self.sites) == 38*k+6+r
        assert min(map(len, self.nb)) >= 4
        assert self.opening not in self.red
        forest(self.adj, self.red)
        forest(self.adj, self.nodes-self.red)
        if r >= 8*k-3:
            assert len(self.red) == len(cells)//2
        self.parts = sectors
        self.total_visits = 0

    def sector(self, j, path):
        return tuple(self.starts[j]+x for x in path)

    def lift(self, closed, choose, omit_opening=False):
        # A witness path around the ring. A port at the start of a sector
        # is 0 or 3, and at its end it is 1 or 2. Across a joint 1 meets 0.
        k, r = self.k, self.r
        request = None if omit_opening else 2
        if closed:
            request = closed
        i, j = (0, 1) if request is None else sorted(ROOT_TURNS[request])[0]
        out = []
        missing = [None]*k
        def append(q, path):
            out.extend(self.sector(q, path))
        def full(q, a, b, omit=None, turn=None):
            g = disk(self.parts[q])
            required = g.nodes-({omit} if omit is not None else set())
            for t in g.single(a, b):
                if set(t) != required:
                    continue
                if turn is not None:
                    h = t.index(7)
                    if turn in (t[h-1], t[h+1]):
                        continue
                return t
            raise AssertionError((q, a, b, omit, turn))

        def cross(q, a, b):
            assert a in (0, 3) and b in (1, 2)
            return full(q, a, b)
        def opposite_right(left):
            return 2 if left == 0 else 1
        def opposite_left(right):
            return 3 if right == 1 else 0

        def ordinary(h, a, b):
            # Full S, full B, deficient D, full S.
            q = 4*h
            append(q, cross(q, a, opposite_right(a)))
            append(q+1, cross(q+1, 3-a, 1))
            end = 3-b
            gone = choose(h, middle_holes(D, 0, end))
            missing[h] = self.starts[q+2]+gone
            append(q+2, full(q+2, 0, end, gone))
            append(q+3, cross(q+3, opposite_left(b), b))

        # Start at the free end in the second block and finish at the
        # free end in the first. Between them follow the forward ring order.
        start = 0
        if not closed:
            first, last = next(disk(B).terminal(0, 2, 3))
            append(5, last[::-1])
            append(4, full(4, 2, 1))
            append(5, first)
            right = 1 if k > 2 else 1+i//3
            append(6, full(6, 3, 3-right))
            append(7, full(7, opposite_left(right), right))
            start = 2
        incoming = 3*((j-1 + r) % 2) if closed else 0
        for h in range(start, k):
            end = i//3+1 if h == k-1 else 1
            ordinary(h, incoming, end)
            incoming = 3 if end == 2 else 0
        append(4*k, full(4*k, i, j, 7 if omit_opening else None, request))
        chain = []
        row = j-1
        for col in range(r):
            chain += [2*col+row, 2*col+1-row]
            row = 1-row
        append(4*k+1, chain)
        if not closed:
            a = 3*row
            append(0, full(0, a, opposite_right(a)))
            append(1, full(1, 3-a, 1))
            first, last = next(disk(D).terminal(0, 1, 2))
            append(2, first)
            append(3, full(3, 0, 3))
            append(2, last)
        lost = {x for x in missing if x is not None}
        assert len(lost) == (k if closed else k-2)
        if omit_opening:
            lost.add(self.opening)
        assert self.nodes-set(out) == lost and len(set(out)) == len(out)
        for a, b in zip(out, out[1:]):
            assert b in self.adj[a], (a, b)
        if closed:
            assert out[0] in self.adj[out[-1]]
        self.total_visits += 1
        return out, lost



def two_blocks(r):
    """Join the extra even traces. Each flank omission can be chosen separately."""
    s = Sphere(2, r)
    P = disk(S)
    H = {}
    for x, y in P.double(0, 1, 2, 3):
        if len(x+y) == len(S)-1:
            h, = P.nodes-set(x+y)
            H[h] = (x, y)
    assert H.keys() == HS

    def spanning_pair(t):
        return next((a, b) for a, b in disk(t).double(0, 1, 2, 3)
                    if len(a+b) == len(t))

    def returning(i, j):
        return next(path for path in P.single(i, j) if len(path) == len(S))

    fixed = {j: spanning_pair(s.parts[j]) for j in (1, 2, 5, 6, 8)}
    fixed[3] = (returning(0, 3),)
    fixed[4] = (returning(1, 2),)
    fixed[9] = (tuple(range(0, 2*r, 2)), tuple(range(1, 2*r, 2)))
    starts = s.starts
    for a, b in product(HS, repeat=2):
        fixed[0] = H[a]
        fixed[7] = H[b]
        edges = [set() for _ in s.nodes]

        def link(i, j):
            assert i in s.adj[j]
            edges[i].add(j)
            edges[j].add(i)

        for j, paths in fixed.items():
            for path in paths:
                v = s.sector(j, path)
                for x, y in zip(v, v[1:]):
                    link(x, y)
            if j == 3:
                continue
            z = (j+1) % len(s.parts)
            for upper, lower in ((1, 0), (2, 3)):
                i = disk(s.parts[j]).ports[upper] if j != 9 else 2*r-3+upper
                h = disk(s.parts[z]).ports[lower] if z != 9 else lower//3
                link(starts[j]+i, starts[z]+h)
        live = s.nodes-{starts[0]+a, starts[7]+b}
        assert all(len(edges[i]) == 2 for i in live)
        assert flood(edges, s.opening, s.nodes) == live
        assert s.adj[s.opening]-edges[s.opening] == {starts[8]+2}
    print("k 2 r", r, "additional cycle tests", len(HS)**2)

def graph_tests():
    for k, r in ((2, 1), (2, 2), (3, 1), (3, 21), (4, 4), (7, 60)):
        g = Sphere(k, r)
        choose = lambda h, s: min(s)
        for turn in ROOT_TURNS:
            g.lift(turn, choose)
        g.lift(False, choose)
        g.lift(False, choose, True)
        print("k", k, "r", r, "order", len(g.nodes), "walks", g.total_visits)


if __name__ == "__main__":
    check(__debug__)
    local()
    graph_tests()
    for length in (1, 2, 13):
        two_blocks(length)
