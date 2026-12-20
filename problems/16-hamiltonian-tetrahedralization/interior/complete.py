"""Integral surface completion on a fixed triangulated boundary.

Call Surface(points, triangles) on integer vertices and triangular boundary
faces indexed from zero. complete(deep) returns the unique set of cells or
None. For empty deep input, use pulls() to get ALL supported completions.
For four-connectivity and minimum degree at least five, pass
allow_squares=True and use completions(deep), also for the empty input.
No optimized (-O) Python. No external packages.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("run without -O")


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def diff(a, b):
    return tuple(x-y for x, y in zip(a, b))


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def sgn(d):
    return (d > 0) - (d < 0)


def boundary(chain):
    """A chain is a dictionary on increasing tuples, with signed values."""
    out = Counter()
    for t, c in chain.items():
        for i in range(len(t)):
            out[t[:i]+t[i+1:]] += (-1 if i % 2 else 1)*c
    return {f: k for f, k in out.items() if k}


def side(arc, x, y, k):
    if x < y:
        arc[x, y] += k
    else:
        arc[y, x] -= k


def graph_component(g, root):
    todo = [root]
    seen = {root}
    for u in todo:
        for v in g[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


class Surface:
    """The caller supplies a boundary triangulation, including facet diagonals."""

    def __init__(self, points, triangles, *, allow_squares=False):
        self.P = tuple(map(tuple, points))
        n = len(self.P)
        assert n >= 12 and len(set(self.P)) == n
        assert all(len(q) == 3 and all(type(i) is int for i in q) for q in self.P)
        self.T = T = {}
        self.nb = nb = [set() for _ in self.P]
        self.adj = adj = defaultdict(list)
        incid = [set() for _ in self.P]
        spokes = [defaultdict(set) for _ in self.P]
        self.flat = flat = defaultdict(set)
        for f in triangles:
            x, y, z = t = tuple(sorted(f))
            assert t not in T and 0 <= x < y < z < n
            a, b, c = (self.P[i] for i in t)
            r, s, u = norm = cross(diff(b, a), diff(c, a))
            w = dot(norm, a)
            sign = 0
            for i, (h, j, k) in enumerate(self.P):
                d = r*h + s*j + u*k - w
                if d:
                    if not sign:
                        sign = 1 if d < 0 else -1
                    assert d*sign < 0, ("not supporting", t, i)
                elif i not in t:
                    flat[t].add(i)
            assert sign
            T[t] = sign
            for i in t:
                j, k = (v for v in t if v != i)
                nb[i].update((j, k))
                spokes[i][j].add(k)
                spokes[i][k].add(j)
                incid[i].add(norm)
        # Extreme vertices, one circle per link, coherent sphere.
        for v in range(n):
            assert any(dot(cross(a, b), c) for a, b, c in combinations(incid[v], 3))
            assert len(nb[v]) >= 5
            assert all(len(w) == 2 for w in spokes[v].values())
            assert graph_component(spokes[v], min(nb[v])) == nb[v]
        assert len(graph_component(nb, 0)) == n
        assert len(T) == 2*n-4 and not boundary(T)
        by_edge = defaultdict(list)
        for f, v in T.items():
            for e, c in boundary({f: v}).items():
                by_edge[e].append((f, c))
        for (x, y), ((f, a), (g, b)) in by_edge.items():
            assert a == -b
            adj[f].append((g, (x, y), a))
            adj[g].append((f, (x, y), b))
            assert nb[x] & nb[y] == (set(f) | set(g)) - {x, y}
        self.groups = {}
        for v, around in enumerate(nb):
            for x, y in combinations(sorted(around), 2):
                if y in nb[x] or (x, y) in self.groups:
                    continue
                common = nb[x] & nb[y]
                groups = []
                while common:
                    u = min(common)
                    part = (common & nb[u]) | {u}
                    assert len(part) <= 2
                    assert all((common & nb[j]) <= part for j in part)
                    common -= part
                    groups.append(sorted(part))
                if len(groups) > 1:
                    assert allow_squares, ("separating four-cycle", x, y)
                    self.groups[x, y] = groups

    def sign(self, q):
        a, b, c, d = (self.P[i] for i in q)
        return sgn(dot(cross(diff(b, a), diff(c, a)), diff(d, a)))

    def degree(self, t):
        return 4 - sum(f in self.T for f in combinations(sorted(t), 3))

    def pulls(self):
        for p in range(len(self.P)):
            if any(p in w for w in self.flat.values()):
                continue
            cells = {tuple(sorted((*f, p))) for f in self.T if p not in f}
            assert boundary({t: self.sign(t) for t in cells}) == self.T
            yield p, cells

    def integrate(self, p, arc):
        """Solve dB = arc, in oriented face coordinates, fixing the minimum."""
        start = next(iter(self.T))
        queue = [start]
        B = {start: 0}
        for f in queue:
            for g, e, a in self.adj[f]:
                value = B[f] - a*arc[e]
                if g not in B:
                    B[g] = value
                    queue.append(g)
                else:
                    assert B[g] == value
        assert len(B) == len(self.T)
        # pF has one boundary triangle iff F has at most one neighbor of p.
        before = min(b for f, b in B.items() if p not in f and
                     sum(v in self.nb[p] for v in f) <= 1)
        return {f: b-before for f, b in B.items() if b != before}

    def _start(self, deep):
        chain = {}
        sites = set()
        for cell in deep:
            a, b, c, d = q = tuple(sorted(cell))
            assert q not in chain and 0 <= a < b < c < d < len(self.P)
            assert self.degree(q) == 4
            w = self.sign(q)
            if not w:
                return None
            chain[q] = w
            sites.update(q)
        arcs = {p: Counter() for p in sites}
        for tri, val in boundary(chain).items():
            for i, p in enumerate(tri):
                x, y = tri[(i+1) % 3], tri[(i+2) % 3]
                if x in self.nb[y]:
                    side(arcs[p], x, y, val)
                    break
            else:
                return None
        return chain, sites, arcs

    def complete(self, deep):
        """Fast path for a nonempty interior set and five-connectivity."""
        assert not self.groups, "use completions() for four-connectivity"
        initial = self._start(deep)
        if initial is None:
            return None
        chain, sites, arcs = initial
        if not chain:
            raise ValueError("use pulls() on the empty input")
        div = {p: boundary(arc) for p, arc in arcs.items()}
        for p in sites:
            for (q,), k in div[p].items():
                if q > p and q not in self.nb[p]:
                    assert div[q][p,] == k
                    shared = self.nb[p] & self.nb[q]
                    if not shared:
                        return None
                    r = min(shared)
                    side(arcs[p], q, r, k)
                    side(arcs[q], p, r, k)
        return self._finish(chain, arcs)

    def _finish(self, chain, arcs):
        sites = set(arcs)
        totals, weights = Counter(), Counter()
        for p in sorted(sites):
            arc = arcs[p]
            for (q,), k in boundary(arc).items():
                if q != p:
                    assert q in self.nb[p]
                    side(arc, q, p, k)
            assert not boundary(arc)
            B = self.integrate(p, arc)
            totals.update(B)
            for f, b in B.items():
                if p not in f:
                    weights[tuple(sorted((*f, p)))] += b
        if any(totals[f] != 1 for f in self.T):
            return None
        for cell, b in weights.items():
            if b:
                if b != 1:
                    return None
                w = self.sign(cell)
                if not w:
                    return None
                chain[cell] = w
        assert boundary(chain) == self.T
        return set(chain)

    def completions(self, deep):
        """Enumerate meshes at minimum degree five, allowing separating squares."""
        initial = self._start(deep)
        if initial is None:
            return
        chain, _, base = initial
        seen = set()
        if not chain:
            for _, tets in self.pulls():
                seen.add(frozenset(tets))
                yield tets
        for p in range(len(self.P)):
            base.setdefault(p, Counter())
        div = {p: boundary(arc) for p, arc in base.items()}
        active = set(self.groups)
        for p, row in div.items():
            for (q,), k in row.items():
                if q > p and q not in self.nb[p]:
                    assert div[q][p,] == k
                    if not self.nb[p] & self.nb[q]:
                        return
                    active.add((p, q))
        dimension = sum(len(g)-1 for g in self.groups.values())
        for records in product(range(-2, 3), repeat=dimension):
            it = iter(records)
            arcs = {p: arc.copy() for p, arc in base.items()}
            for p, q in sorted(active):
                groups = self.groups.get((p, q))
                if not groups:
                    groups = [sorted(self.nb[p] & self.nb[q])]
                residual = div[p].get((q,), 0)
                for j, part in enumerate(groups):
                    delta = residual
                    if j < len(groups)-1:
                        initial_sum = sum(base[p][q, u]-base[p][u, q] for u in part)
                        delta = next(it)-initial_sum
                    residual -= delta
                    side(arcs[p], q, part[0], delta)
                    side(arcs[q], p, part[0], delta)
            assert next(it, None) is None
            tets = self._finish(chain.copy(), arcs)
            if tets and frozenset(tets) not in seen:
                seen.add(frozenset(tets))
                yield tets
