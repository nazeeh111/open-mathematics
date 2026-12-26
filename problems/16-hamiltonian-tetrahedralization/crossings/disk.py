"""Integer algorithms for disjoint paths on an oriented triangulated disk.

Vertices have distinct integer labels. Use oriented triples for the faces,
sorted pairs for sides, and pairs of sides for the noncrossing requests.
Only the standard library is needed. Run with assertions enabled.
"""

from collections import defaultdict, deque
from functools import cached_property
from itertools import chain, pairwise


def edge(a, b):
    return (a, b) if a < b else (b, a)


def directed(t):
    return tuple(zip(t, t[1:] + t[:1]))


def sides(t):
    return tuple(edge(x, y) for x, y in directed(t))


def ham(x, y):
    return (x ^ y).bit_count()


def components(residue, adj):
    todo = set(residue)
    while todo:
        group = [todo.pop()]
        for x in group:
            for y in adj[x]:
                if y in todo:
                    todo.remove(y)
                    group.append(y)
        yield group


class Disk:
    """A simplicial disk with a fixed matching of rim sides."""

    def __init__(self, triangles, matching):
        self.faces = F = tuple(tuple(t) for t in triangles)
        self.matching = M = tuple(tuple(pair) for pair in matching)
        self.owner = owner = {}
        self.V = V = tuple(sorted(set(chain(*F))))
        self.arcs = A = {v: [] for v in V}
        self.at = at = defaultdict(list)
        link = {v: defaultdict(list) for v in V}
        for i, t in enumerate(F):
            assert len(set(t)) == len(t) == 3
            for x, y in directed(t):
                assert (x, y) not in owner
                owner[x, y] = i
                at[edge(x, y)].append(i)
                (z,) = set(t) - {x, y}
                link[z][x].append(y)
                link[z][y].append(x)
        assert len(F) - len(at) + len(V) == 1
        for x, y in at:
            A[x].append(y)
            A[y].append(x)
        assert len(list(components(V, A))) == 1
        for L in link.values():
            assert len(list(components(L, L))) == 1
            assert max(map(len, L.values())) <= 2
        B = [(x, y) for x, y in owner if (y, x) not in owner]
        assert len(B) >= 3 and len(dict(B)) == len(B)
        v = min(B)[0]
        order = []
        for _ in B:
            order.append(v)
            v = dict(B)[v]
        assert v == order[0] and len(set(order)) == len(B)
        self.rim = tuple(order)
        self.ports = ports = sides(self.rim)
        self.inner = tuple(sorted(set(at) - set(ports)))
        self.mark = {}
        for i, pair in enumerate(M):
            assert len(pair) == 2
            for t in pair:
                assert t in ports and t not in self.mark
                self.mark[t] = i
        # A label is the set of matching arcs separating a rim vertex
        # from the first. Each branch in the contour closes in stack order.
        self.label = {}
        self.branches = []
        stack = []
        c = 0
        for x, e in zip(order, ports):
            self.label[x] = c
            if e in self.mark:
                j = self.mark[e]
                if c & (1 << j):
                    assert stack and stack.pop() == j
                else:
                    stack.append(j)
                    self.branches.append((j, c))
                c ^= 1 << j
        assert c == 0 and not stack
        self.nodes = sorted(set(self.label.values()))
        self.parents = dict(self.branches)

    def distances(self, start, closed=()):
        """Shortest distances, giving length zero to the closed sides."""
        closed = set(closed)
        q = deque([start])
        d = {start: 0}
        while q:
            x = q.popleft()
            for y in self.arcs[x]:
                a = int(edge(x, y) not in closed)
                if d.get(y, len(self.V)) > d[x] + a:
                    d[y] = d[x] + a
                    (q.append if a else q.appendleft)(y)
        return d

    def feasible(self, closed=()):
        """No prescribed pair may lose its own terminal."""
        closed = set(closed)
        for v in self.rim:
            d = self.distances(v, closed)
            if any(d[u] < ham(c, self.label[v]) for u, c in self.label.items()):
                return False
        return True

    def trace(self, live):
        """Return the requested paths, omitting closed components."""
        live = set(live)
        assert live.intersection(self.ports) == self.mark.keys()
        used = set()
        paths = []
        for a, b in self.matching:
            route = []
            e, j = a, None
            while e != b:
                (i,) = set(self.at[e]) - {j}
                assert i not in used
                used.add(i)
                route.append(i)
                (e,) = live.intersection(sides(self.faces[i])) - {e}
                j = i
            paths.append(route)
        return paths

    def route(self, closed=()):
        """Construct a linkage, or return None when infeasible."""
        closed = set(closed)
        if not self.feasible(closed):
            return None
        label = self.label.copy()
        for u in self.V:
            if u in label:
                continue
            d = self.distances(u, closed)
            label[u] = next(
                z
                for z in self.nodes
                if all(ham(y, z) <= d[v] for v, y in label.items())
            )
        return self.trace(e for e in self.at if label[e[0]] != label[e[1]])

    def tight(self):
        """Return a chord or a tight proper path, if present."""
        boundary = set(self.rim)
        for x, y in self.inner:
            if x in boundary and y in boundary:
                return (x, y)
        for x in self.rim:
            path = {x: (x,)}
            q = [x]
            for u in q:
                for v in self.arcs[u]:
                    if v in path:
                        continue
                    if v in boundary:
                        if x != u and len(path[u]) == ham(self.label[x], self.label[v]):
                            return path[u] + (v,)
                    else:
                        q.append(v)
                        path[v] = path[u] + (v,)
        return None

    @cached_property
    def dual(self):
        G = {i: [] for i in range(len(self.faces))}
        for t in self.inner:
            i, j = self.at[t]
            G[i].append(j)
            G[j].append(i)
        return G

    def cut(self, path):
        """Split a feasible request into its two independent requests."""
        wall = {edge(x, y) for x, y in pairwise(path)}
        active = self.label[path[0]] != self.label[path[-1]]
        assert all(t in self.inner for t in wall)
        assert len(wall) == (
            ham(self.label[path[0]], self.label[path[-1]]) if active else 1
        )
        G = {i: [] for i in self.dual}
        for t in self.inner:
            if t not in wall:
                i, j = self.at[t]
                G[i].append(j)
                G[j].append(i)
        left, right = components(G, G)
        A, B = [], []
        for (a, b), run in zip(self.matching, self.route()):
            p, i = a, run[0]
            for j in run[1:]:
                t = tuple(sorted(set(self.faces[i]) & set(self.faces[j])))
                if t in wall:
                    assert active
                    (A if i in left else B).append((p, t))
                    p = t
                i = j
            (A if i in left else B).append((p, b))
        return tuple(
            Disk([self.faces[i] for i in sorted(part)], M)
            for part, M in ((left, A), (right, B))
        )

    def split(self):
        if not self.feasible():
            raise ValueError("infeasible matching")
        path = self.tight() if self.matching else None
        if path is None:
            yield self
            return
        for sub in self.cut(path):
            yield from sub.split()

    def status(self):
        """Classify interior sides, without a covering requirement."""
        parts = list(self.split())
        status = {e: "forced" for e in self.inner}
        for sub in parts:
            for e in sub.inner:
                status[e] = "optional" if sub.matching else "unused"
            for e in sub.ports:
                if e in status and e not in sub.mark:
                    status[e] = "unused"
        return status


class Puncture:
    """The cyclic cover made by doubling one interior side."""

    def __init__(self, disk, special):
        self.D, self.e = D, e = disk, special
        assert e in D.inner
        # An integer voltage records crossing a fixed dual arc leaving
        # the digon for the rim. Each ordinary face has voltage sum zero.
        a, b = e
        start = D.owner[a, b]
        H = self.voltage = {uv: 0 for uv in D.owner}
        H[a, b] = -1
        queue = [start]
        prev = {start: None}
        for i in queue:
            for u, v in directed(D.faces[i]):
                if (v, u) not in H:
                    break
                j = D.owner[v, u]
                if j not in prev and edge(u, v) != e:
                    queue.append(j)
                    prev[j] = (i, u, v)
            else:
                continue
            H[u, v] = 1
            while i != start:
                i, u, v = prev[i]
                H[u, v], H[v, u] = 1, -1
            break
        else:
            raise AssertionError("no radial cut")
        assert all(sum(H[t] for t in directed(f)) == 0 for f in D.faces)
        assert sum(H[t] for t in directed(D.rim)) == 1
        adj = self.adj = defaultdict(set)
        for (u, v), w in H.items():
            adj[u].add((v, w))
            adj[v].add((u, -w))
        self.limit = max(len(D.V), 2 * len(D.matching) + 2)
        self.cache = {}

    def reach(self, u):
        if u not in self.cache:
            q = [(u, 0)]
            dist = {q[0]: 0}
            for x, i in q:
                r = dist[x, i]
                if r == self.limit:
                    continue
                for y, w in self.adj[x]:
                    if (y, i + w) not in dist:
                        q.append((y, i + w))
                        dist[y, i + w] = r + 1
            self.cache[u] = [(x, i, d) for (x, i), d in dist.items()]
        return self.cache[u]

    def via(self, j):
        """Return one linkage using the special side on strand j, if possible."""
        D, e = self.D, self.e
        stem = D.parents[j]
        unit = 1 << j
        depth = {c: ham(c, stem) - int(bool(c & unit)) for c in D.nodes}

        def distance(i, c, k, b):
            return (abs(i - k) + depth[c] + depth[b]) if i != k else ham(c, b)

        def fits(x, i, c):
            for y, shift, d in self.reach(x):
                if y == x:
                    k, b = i, c
                elif y in L:
                    k, b = L[y]
                else:
                    continue
                if distance(i, c, k + 2 * shift, b) > d:
                    return False
            return True

        L = {}
        i = 0
        for uv in directed(D.rim):
            u, v = uv
            c = D.label[u]
            assert (i & 1) == int(bool(c & unit))
            L[u] = (i, c)
            if D.mark.get(edge(u, v)) == j:
                i += 1
            i -= 2 * self.voltage[u, v]
        assert i == 0
        if not all(fits(x, *p) for x, p in L.items()):
            return None

        def choose(v):
            n = len(D.V)
            for i in range(3 * n + 2, -3 * n - 3, -1):
                for c in D.nodes:
                    if (i & 1) == int(bool(c & unit)) and fits(v, i, c):
                        return i, c
            raise AssertionError("orbit extension failed")

        for v in e + D.V:
            if v not in L:
                L[v] = choose(v)
        live = set()
        for (x, y), w in self.voltage.items():
            i, c = L[x]
            k, b = L[y]
            d = distance(i, c, k + 2 * w, b)
            assert d <= 1
            if d:
                live.add(edge(x, y))
        paths = D.trace(live)
        assert any(
            e in sides(D.faces[i]) and e in sides(D.faces[k])
            for i, k in zip(paths[j], paths[j][1:])
        )
        return paths

    def approach(self, paths):
        """Find a simple chain of crossed sides from the rim ending at e.
        The paths argument is a successful return value of via().
        """
        D, special = self.D, self.e
        live = {
            tuple(sorted(set(D.faces[i]) & set(D.faces[j])))
            for run in paths
            for i, j in pairwise(run)
        }
        assert special in live
        q = list(D.rim)
        path = {x: (x,) for x in q}
        for x in q:
            if x in special:
                return path[x] + (next(v for v in special if x != v),)
            for y in D.arcs[x]:
                if y not in path and edge(x, y) in live:
                    q.append(y)
                    path[y] = path[x] + (y,)
        raise AssertionError("no approach to the specified side")
