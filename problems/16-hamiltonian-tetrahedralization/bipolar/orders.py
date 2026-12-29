"""Orders, cuts and clauses for a triangular disk. Python 3.10+.

Sites are 0,...,n-1. A red set is a set of indices. Boolean variable
i+1 is true at red site i. Its negation is -(i+1). A clause is a tuple.
The examples use deterministic rotations and integer or rational coordinates.
"""
from collections import defaultdict, deque
from itertools import combinations


def edge(a, b):
    return (a, b) if a < b else (b, a)


def sides(t):
    return combinations(sorted(t), 2)


def area(P, a, b, c):
    x, y = P[a]
    u, v = P[b]
    r, s = P[c]
    return (u - x) * (s - y) - (v - y) * (r - x)


def literal(v, red):
    return (v + 1) if red else -(v + 1)


def accepts(clauses, red):
    return all(any(((abs(v) - 1) in red) == (v > 0) for v in c)
               for c in clauses)


def solve(n, clauses):
    """Find an assignment by two stack searches of the implication graph."""
    adj, rev = defaultdict(list), defaultdict(list)
    literals = [s * (v + 1) for v in range(n) for s in (-1, 1)]
    for c in clauses:
        if not c:
            return None
        assert len(c) in (1, 2)
        a, b = c[0], c[-1]
        for u, v in [(-a, b), (-b, a)]:
            adj[u].append(v)
            rev[v].append(u)
    done, post = set(), []
    for u in literals:
        if u in done:
            continue
        stack = [(u, False)]
        while stack:
            v, leaving = stack.pop()
            if leaving:
                post.append(v)
            elif v not in done:
                done.add(v)
                stack.append((v, True))
                stack.extend((w, False) for w in adj[v])
    component = {}
    for index, u in enumerate(reversed(post)):
        if u in component:
            continue
        component[u] = index
        todo = [u]
        for v in todo:
            for w in rev[v]:
                if w not in component:
                    component[w] = index
                    todo.append(w)
    red = set()
    for i in range(1, n + 1):
        if component[i] == component[-i]:
            return None
        if component[i] > component[-i]:
            red.add(i - 1)
    assert accepts(clauses, red)
    return red


class Disk:
    """Input consists of projected sites, the ordered rim and all triangles.

    The rim (x,y,z) specifies the marks xy,yz. Triangles include the cap.
    """
    def __init__(self, P, F, T):
        self.P = P
        self.F = F
        self.n = len(P)
        self.sites = range(self.n)
        self.T = tuple(tuple(sorted(t)) for t in T)
        self.cap = self.T.index(tuple(sorted(F)))
        self.rim = set(sides(F))
        assert len(self.T) == 2 * self.n - 4
        self.inc = defaultdict(list)
        self.N = [set() for _ in P]
        self.tip = {}
        self.next = [{} for _ in P]
        for j, t in enumerate(self.T):
            a, b, c = t
            sign = area(P, a, b, c)
            assert sign
            if (sign < 0) != (j == self.cap):
                b, c = c, b
            for u, v, w in [(a, b, c), (b, c, a), (c, a, b)]:
                assert v not in self.next[u]
                self.next[u][v] = w
                self.N[u].update((v, w))
                e = edge(u, v)
                self.inc[e].append(j)
                self.tip[j, e] = w
        self.E = set(self.inc)
        assert len(self.E) == 3 * self.n - 6
        self.star = []
        for v in self.sites:
            seq = [min(self.N[v])]
            while self.next[v][seq[-1]] != seq[0]:
                seq.append(self.next[v][seq[-1]])
                assert len(seq) <= len(self.N[v])
            assert set(seq) == self.N[v]
            self.star.append(seq)
        self.free = set()
        self.opposite = {}
        self.parents = [set() for _ in P]
        for e, js in self.inc.items():
            a, b = e
            j, k = js
            c, d = self.tip[j, e], self.tip[k, e]
            self.opposite[j, e] = d
            self.opposite[k, e] = c
            if e in self.rim:
                continue
            assert area(P, a, b, c) * area(P, a, b, d) < 0
            if area(P, c, d, a) * area(P, c, d, b) < 0:
                self.free.add(e)
            for v, w in ((a, b), (b, a)):
                r = self.next[v][w]
                q = d if r == c else c
                if area(P, v, q, r) < 0:
                    self.parents[v].add(w)
        self.S = self.E - self.free

    def four_connected(self):
        return self.n >= 6 and all(len(self.N[a] & self.N[b]) == 2
                                   for a, b in self.E)

    def protected(self):
        """Retain nonfree edges and all spokes at nonsaturated sites."""
        G = set(self.S)
        for v in self.sites:
            if v not in self.F and (len(self.N[v]) < 4 or
                                    len(self.parents[v]) != 2):
                G.update(edge(u, v) for u in self.N[v])
        return G

    def order(self, sequence, G=None):
        """Assign a rank to each site and check bipolarity on G."""
        if G is None:
            G = self.E
        assert sorted(sequence) == list(self.sites)
        x, y, _ = self.F
        rank = [0] * self.n
        for j, v in enumerate(sequence):
            rank[v] = j
        before, after = set(), set()
        for a, b in G:
            if rank[a] > rank[b]:
                a, b = b, a
            before.add(a)
            after.add(b)
        if len(before) == len(after) == self.n - 1 and x not in after and y not in before:
            return rank
        return None

    def ideal(self, rank, G=None):
        if G is None:
            G = self.E
        x, y, z = self.F
        C = [(x + 1,), (-y - 1,), (z + 1,)]
        for a, b in G:
            if rank[a] > rank[b]:
                a, b = b, a
            C.append((a + 1, -b - 1))
        return C

    def direct(self, rank, incident=False, allowed=None):
        """Return the full clauses, or the binary incident version."""
        if allowed is None:
            allowed = self.free
        C = self.ideal(rank)
        for j, t in enumerate(self.T):
            a, b, c = sorted(t, key=rank.__getitem__)
            for v, red, others in ((c, True, (a, b)), (a, False, (b, c))):
                tips = []
                for u in others:
                    side = edge(v, u)
                    w = self.opposite[j, side]
                    if side in allowed and (rank[v] < rank[w]) == red:
                        tips.append(literal(w, not red))
                if not tips:
                    tips.append(literal(v, not red))
                base = edge(*others)
                if not incident and base in allowed:
                    w = self.opposite[j, base]
                    tips.append(literal(w, not red))
                C.append(tuple(tips))
        return C

    def isolated(self, rank, allowed=None):
        if allowed is None:
            allowed = self.free
        C = self.ideal(rank)
        for j, t in enumerate(self.T):
            a, b, c = sorted(t, key=rank.__getitem__)
            if not any(e in allowed for e in sides(t)):
                C.extend([(a + 1,), (-c - 1,)])
            for e in sides(t):
                u = self.opposite[j, e]
                C.extend([(a + 1, u + 1), (-c - 1, -u - 1)])
        return C

    def fans(self, rank, cap=None):
        C = self.ideal(rank)
        x, y, _ = self.F
        for v in self.sites:
            if v in (x, y):
                continue
            L = self.star[v]
            for red in (True, False):
                lower = [(rank[w] < rank[v]) == red for w in L]
                start, = (i for i, b in enumerate(lower) if b and not lower[i - 1])
                k = sum(lower)
                assert all(lower[(start + i) % len(L)] for i in range(k))
                if k == 1:
                    continue
                rays = [L[(start + i) % len(L)] for i in range(-1, k + 1)]

                def capacity(sites, sign):
                    q = 0
                    for i in range(1, k):
                        if cap is not None and i > cap:
                            break
                        if edge(v, sites[i]) not in self.free:
                            break
                        if sign * area(self.P, v, sites[0], sites[i + 1]) <= 0:
                            break
                        q = i
                    return q

                left = capacity(rays, 1)
                right = capacity(rays[::-1], -1)
                u, w = (literal(i, not red) for i in (rays[0], rays[-1]))
                if left + right < k - 1:
                    C.append((literal(v, not red),))
                elif min(left, right) >= k - 1:
                    C.append((u, w))
                else:
                    if left < k - 1:
                        C.append((w,))
                    if right < k - 1:
                        C.append((u,))
        return C

    def regions(self, G):
        """Components under adjacency across sides outside G."""
        adj = [[] for _ in self.T]
        for e in self.E - G:
            i, j = self.inc[e]
            adj[i].append((e, j))
            adj[j].append((e, i))
        groups = []
        ids = [None] * len(self.T)
        for i in range(len(self.T)):
            if ids[i] is not None:
                continue
            ids[i] = len(groups)
            queue = [i]
            for j in queue:
                for _, k in adj[j]:
                    if ids[k] is None:
                        ids[k] = ids[i]
                        queue.append(k)
            groups.append(queue)
        return adj, groups, ids

    def core(self, rank, G, indexed=False):
        """Binary clauses for a bipolar spanning subgraph G."""
        assert self.rim <= G <= self.E
        C = self.ideal(rank, G)
        _, groups, ids = self.regions(G)
        windows = [[] for _ in groups]
        chain = {}
        for j, nodes in enumerate(groups):
            boundary = defaultdict(list)
            for index in nodes:
                for e in sides(self.T[index]):
                    if e in G:
                        a, b = e
                        boundary[a].append(b)
                        boundary[b].append(a)
            assert all(len(A) == 2 for A in boundary.values())
            source = min(boundary, key=rank.__getitem__)
            sink = max(boundary, key=rank.__getitem__)
            C.extend([(source + 1,), (-sink - 1,)])
            for c, v in enumerate(boundary[source]):
                prev = source
                while v != sink:
                    assert rank[prev] < rank[v]
                    chain[j, v] = c
                    neighbors = boundary[v]
                    u = neighbors[0] if neighbors[1] == prev else neighbors[1]
                    prev, v = v, u
                assert rank[prev] < rank[v]
            chain[j, source] = chain[j, sink] = 0
        for v in self.sites:
            if v in self.F:
                continue
            L = self.star[v]
            d = len(L)
            # Each queue stores monotone ranks in the open semicircle.
            queues = {(c, s): deque() for c in range(2) for s in (-1, 1)}
            tags = []
            for w in L:
                e = edge(w, v)
                j = ids[self.inc[e][0]]
                tags.append(None if e in G else (j, chain[j, w]))
            r = 1
            fixed = 0
            for left, u in enumerate(L):
                if left and tags[left] is None:
                    fixed -= 1
                for q in queues.values():
                    while q and q[0][0] <= left:
                        q.popleft()
                while r < left + d and area(self.P, v, u, L[r % d]) > 0:
                    w = L[r % d]
                    tag = tags[r % d]
                    if tag is None:
                        fixed += 1
                    else:
                        for s in (-1, 1):
                            q = queues[tag[1], s]
                            while q and s * rank[q[-1][1]] <= s * rank[w]:
                                q.pop()
                            q.append((r, w))
                    r += 1
                assert r >= left + 2
                if fixed:
                    continue
                j = tags[(left + 1) % d][0]
                for s in (-1, 1):
                    extrema = {c: queues[c, s][0][1] for c in (0, 1)
                               if queues[c, s]}
                    cv = chain[j, v]
                    if cv not in extrema or s * rank[extrema[cv]] < s * rank[v]:
                        extrema[cv] = v
                    clause = tuple(literal(w, s < 0) for w in extrema.values())
                    C.append(clause)
                    windows[j].append(clause)
        return (C, groups, ids, windows) if indexed else C
