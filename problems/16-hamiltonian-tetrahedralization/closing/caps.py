"""A bound independent of the circumference for two polygon caps."""
from collections import Counter, defaultdict
from itertools import combinations

from strip import (Plan, State, admissible, alternating, close, indexed_output, loops,
                   merge, repair, reverse_trace, rotate)


def opposite(edge, u):
    i, j = edge
    assert u in edge
    return i if u == j else j


class Polygon:
    """Edges of its triangle tree, with a leaf for every rim side.

    The n internal nodes have names 0,...,n-1 and leaves have names n+i.
    Each edge has an integer label. Labels 0,...,m-1 are the rim contacts.
    """

    def __init__(self, triangles):
        self.triangles = tuple(tuple(t) for t in triangles)
        self.n = len(self.triangles)
        self.m = self.n+2
        owners = defaultdict(list)
        for i, triangle in enumerate(self.triangles):
            for x, y in combinations(sorted(triangle), 2):
                owners[x, y].append(i)
        self.edges = []
        for j in range(self.m):
            u, = owners.pop(tuple(sorted((j, (j+1) % self.m))))
            self.edges.append((u, self.n+j))
        self.edges.extend(tuple(pair) for pair in owners.values())
        self.adj = defaultdict(list)
        for t, (u, v) in enumerate(self.edges):
            self.adj[u].append(t)
            self.adj[v].append(t)
        assert all(len(self.adj[i]) == 3 for i in range(self.n))
        self.color = [-1] * len(self.edges)
        stack = [0]
        while stack:
            v = stack.pop()
            if v >= self.n:
                continue
            free = sorted({0, 1, 2}-{self.color[t] for t in self.adj[v]})
            for t in self.adj[v]:
                if self.color[t] == -1:
                    self.color[t] = free.pop()
                    stack.append(opposite(self.edges[t], v))
        assert -1 not in self.color

    def paths(self, c):
        """Edge paths left when color c is omitted."""
        done = set()
        for i in range(self.m):
            if i in done or self.color[i] == c:
                continue
            path = []
            v = self.n+i
            t = i
            while True:
                path.append(t)
                v = opposite(self.edges[t], v)
                if v >= self.n:
                    break
                t, = [u for u in self.adj[v] if u != t and self.color[u] != c]
            done.update(path)
            yield i, v-self.n, path
        assert len(done) == len(self.edges)-self.color.count(c)

    def pair_balance(self, c):
        # In the two remaining colors each path can be interchanged.
        # Pair consecutive participating rim contacts and solve each
        # alternating circuit with one such pair temporarily removed.
        a, b = sorted({0, 1, 2}-{c})
        alt = {}
        for i, j, path in self.paths(c):
            alt[i] = (j, path)
            alt[j] = (i, path)
        ids = sorted(alt)
        order = {i: ids[t ^ 1] for t, i in enumerate(ids)}
        seen = set()
        high = 1
        for u in ids:
            if u in seen:
                continue
            v = u
            sign = 1
            segment = []
            while v not in seen:
                w, path = alt[v]
                seen.update([v, w])
                segment.append((path, sign if self.color[v] == a else -sign))
                # Equal or opposite colors at the ends of the path.
                if self.color[v] != self.color[w]:
                    sign = -sign
                sign = -sign
                v = order[w]
            assert v == u
            orientation = 1
            if sign == -1:
                orientation = high
                high = -high
            for path, s in segment:
                if s*orientation < 0:
                    for t in path:
                        self.color[t] = 3-c-self.color[t]
        diff = 0
        for z in self.color[:self.m]:
            diff += (z == a)-(z == b)
            assert abs(diff) <= 3
        assert abs(diff) <= 2

    def discrepancy(self):
        count = [0]*3
        err = 0
        for j, c in enumerate(self.color[:self.m], 1):
            count[c] += 1
            err = max(err, *(abs(3*x-j) for x in count))
        return err

    def balance(self):
        """Give every color a prefix error at most three, then equalize."""
        for i in range(self.m.bit_length()+5):
            if self.discrepancy() <= 9:
                break
            self.pair_balance(i % 3)
        assert self.discrepancy() <= 9
        while True:
            cnt = Counter(self.color[:self.m])
            a, b, c = sorted(range(3), key=lambda j: cnt[j])
            if cnt[c]-cnt[a] <= 2:
                break
            self.pair_balance(b)
        assert self.discrepancy() <= 9
        for i in range(self.n):
            assert len({self.color[t] for t in self.adj[i]}) == 3

    def cover(self, c):
        x = tuple(i for i in range(self.m) if self.color[i] != c)
        index = {j: i for i, j in enumerate(x)}
        p = [-1]*len(x)
        edges = []
        ports = {}
        for i, j, path in self.paths(c):
            p[index[i]], p[index[j]] = index[j], index[i]
            edges.extend(self.edges[t] for t in path[1:-1])
            for u in (i, j):
                ports[u] = self.edges[u][0]
        assert len(x)//2 in (self.m//3, (self.m+2)//3)
        return State(x, tuple(p)), (edges, ports)

    def alternatives(self):
        # The extra choice changes just one active port of a two-leaf ear.
        ear = next(row for i, row in self.adj.items() if i < self.n and
                   sum(t < self.m for t in row) == 2)
        i, j = [t for t in ear if t < self.m]
        ans = [self.cover(c) for c in range(3)]
        a, b = self.color[i], self.color[j]
        self.color[i], self.color[j] = b, a
        ans.extend(self.cover(c) for c in (a, b))
        self.color[i], self.color[j] = a, b
        return ans


def move_unit(a, move):
    """Realize a legal subset of one-place moves, using at most three layers."""
    n = a.n
    if not any(move):
        return
    if all(move):
        a.uniform(0)
        return
    old = a.s
    ends = [i for i in range(n) if move[i] and not move[(i+1) % n]]
    ids = [min(i, j) for i, j in enumerate(old.p)]
    postpone = []
    for i in ends:
        u, v = ids[i], ids[(i+1) % n]
        if u == v:
            postpone.append(i)
        else:
            ids = [v if t == u else t for t in ids]
    if 2*len(postpone) == n:
        a.uniform(1)
        move_unit(a, move)
        return
    now = [1]*n
    later = [1]*n
    for i in ends:
        bits = later if i in postpone else now
        while move[i]:
            bits[i] = 0
            i = (i-1) % n
    a.add(now)
    if postpone:
        a.add(later)
    assert a.s.x == tuple(x-r for x, r in zip(old.x, move))


def place(a, target):
    d = [x-y for x, y in zip(a.s.x, target)]
    assert min(d) >= 0
    before = len(a.trace)
    for t in range(1, max(d)+1):
        move_unit(a, [r >= t for r in d])
    k = a.n//2
    assert len(a.trace)-before <= 2*max(d)+(a.m-a.n)//k
    assert a.s.x == tuple(target)


def template(k, h):
    assert k >= 2 and h >= 1 and abs(h-k) <= 2
    n = 2*k
    z = tuple(i+min(i//2, h) for i in range(n))
    j = [i for i in range(0, n, 2) if i <= 2*h and (i or h >= k)]
    assert all(v-u == 2 for u, v in zip(j, j[1:]))
    return z, j


def fixed_width(m, start, end, length):
    """Join balanced covers at every length of at least 92 layers."""
    n = len(start.x)
    k, h = n//2, m-n
    assert n == len(end.x) and length >= 92
    assert alternating(start.p) and alternating(end.p)
    assert admissible(m, start, end, length)
    z, reservations = template(k, h)
    offset = min(x-u for x, u in zip(start.x, z))
    near = tuple(u+offset for u in z)
    far = tuple(u-19 for u in near)
    t = max(i+n*((far[0]-y)//m) for i, y in enumerate(end.x))
    while any(v > u for u, v in zip(far, end.reindex(m, t).x)):
        t -= 1
    end = indexed_output(m, start, end, length, t)
    assert max(x-u for x, u in zip(start.x, near)) <= 10
    assert max(u-y for u, y in zip(far, end.x)) <= (17 if h < k else 19)
    a = Plan(m, start)
    b = Plan(m, end.reverse(m))
    place(a, near)
    place(b, State(far, end.p).reverse(m).x)
    goal = b.s.reverse(m)
    prefix = len(a.trace)
    ell = length-prefix-len(b.trace)
    assert ell >= (38 if h < k else 30)
    q = rotate(goal.p, ell-38)
    gap = n+reservations[0]-reservations[-1]
    assert 2 <= gap <= 6
    merge(a, q, reservations, gap)
    repair(a, q, reservations)
    cost, parity = divmod(len(a.trace)-prefix, 2)
    assert not parity and cost <= (19 if h < k else 11)
    a.uniform(0, 19-cost)
    a.uniform(1, ell-19-cost)
    assert a.s.x == goal.x and loops(a.s.p, goal.p)[0] == 1
    return a.trace + reverse_trace(m, b.trace)


def turn(m, left, right, length, edge):
    """Avoid a specified edge at a cap triangle of the left polygon."""
    start, first = left.cover(left.color[edge])
    end, last = next((s, cap) for s, cap in right.alternatives()
                     if len(s.x) == len(start.x) and admissible(m, start, s, length))
    if length < min(3*m, 92):
        raise ValueError("outside the guaranteed range of the cap theorem")
    join = close if length < 92 else fixed_width
    return start, end, first, last, join(m, start, end, length)
