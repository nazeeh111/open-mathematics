"""Contour switches in a projected disk. The solver enumerates parity groups."""

from collections import defaultdict, namedtuple
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from numbers import Rational


def key(*points):
    return tuple(sorted(points))


def cartesian(points):
    """Normalize finite exact points once, including negatively scaled rows."""
    mapping = isinstance(points, Mapping)
    rows = list(points.values() if mapping else points)
    widths = {len(row) for row in rows}
    if widths not in ({3}, {4}):
        raise ValueError("Use uniformly Cartesian or uniformly homogeneous rows")
    if any(not isinstance(x, Rational) for row in rows for x in row):
        raise ValueError("Use integer or rational coordinates")
    if widths == {4}:
        if any(row[3] == 0 for row in rows):
            raise ValueError("The finite chart requires nonzero denominators")
        rows = [tuple(Fraction(v, row[3]) for v in row[:3]) for row in rows]
    return dict(zip(points, rows)) if mapping else rows


def determinant(a, b, c, d):
    """Cartesian oriented volume times six for four finite points."""
    if not (len(a) == len(b) == len(c) == len(d) == 3):
        a, b, c, d = cartesian((a, b, c, d))
    ax, ay, az = a[0] - d[0], a[1] - d[1], a[2] - d[2]
    bx, by, bz = b[0] - d[0], b[1] - d[1], b[2] - d[2]
    cx, cy, cz = c[0] - d[0], c[1] - d[1], c[2] - d[2]
    return ax * (by * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by * cx)


def relink(labels, a, b):
    x, y = labels[a], labels[b]
    if x == y:
        return None
    return tuple(x if i == y else i for i in labels)


def components(graph):
    labels = {}
    for x in graph:
        if x in labels:
            continue
        todo = [x]
        labels[x] = x
        while todo:
            for w in graph[todo.pop()]:
                if w not in labels:
                    labels[w] = x
                    todo.append(w)
    return labels


Switch = namedtuple("Switch", "link miss base side central")
Group = namedtuple("Group", "sites conflicts cost")


class Disk:
    def __init__(self, points, p, triangles):
        self.P = cartesian(points)
        self.p = p
        self.D = [key(*t) for t in triangles]
        self.E = defaultdict(list)
        self.tr = defaultdict(list)
        self.N = defaultdict(set)
        for i, t in enumerate(self.D):
            for a in t:
                self.tr[a].append(i)
            for a, b in combinations(t, 2):
                self.E[a, b].append(i)
                self.N[a].add(b)
                self.N[b].add(a)
        assert all(1 <= len(z) <= 2 for z in self.E.values())
        self.outer = [e for e, ts in self.E.items() if len(ts) == 1]
        self.rim = {v for e in self.outer for v in e}
        self.inner = set(self.N) - self.rim
        self.X = {x for x in self.inner if len(self.N[x]) in (4, 5)}
        self.moves = {}
        for (a, b), ts in self.E.items():
            if len(ts) != 2:
                continue
            x, y = [next(iter(set(self.D[i]) - {a, b})) for i in ts]
            left, middle, right = [self.det(x, y, u, v) for u, v in [(p, a), (a, b), (b, p)]]
            if left * right > 0 and left * middle >= 0:
                self.moves[a, b] = (x, y, bool(middle))

    def det(self, *q):
        return determinant(*(self.P[i] for i in q))

    def rim_marks(self, c):
        return [e for e in self.outer if c[e[0]] != c[e[1]]]

    def contour(self, c):
        graph = {i: [] for i, (a, b, d) in enumerate(self.D) if not (c[a] == c[b] == c[d])}
        marks = self.rim_marks(c)
        assert len(marks) in (0, 2)
        for (a, b), t in self.E.items():
            if len(t) == 2 and c[a] != c[b]:
                i, j = t
                graph[i].append(j)
                graph[j].append(i)
        if marks:
            i, j = [self.E[e][0] for e in marks]
            graph[i].append(j)
            graph[j].append(i)
        assert all(len(v) == 2 for v in graph.values())
        return graph

    def analyze(self, c, allowed=None):
        if any(c[v] not in (0, 1) for v in self.N):
            raise ValueError("Use colors 0 and 1")
        G = self.contour(c)
        assert len(G) == len(self.D)
        idx = components(G)
        num = {a: i for i, a in enumerate(sorted(set(idx.values())))}
        k = len(num)
        X = {}
        eligible = self.X if allowed is None else self.X.intersection(allowed)
        for x in eligible:
            if sum(c[x] == c[u] for u in self.N[x]) != 2:
                continue
            link = key(*{num[idx[i]] for i in self.tr[x]})
            if len(link) < 2:
                continue
            assert len(link) == 2
            if len(self.N[x]) == 4:
                X[x] = Switch(link, None, None, [], False)
                continue
            (miss,) = [i for i in self.tr[x] if all(c[t] != c[x] for t in self.D[i] if t != x)]
            base = tuple(u for u in self.D[miss] if u != x)
            side = [key(x, u) for u in base if key(x, u) in self.moves]
            X[x] = Switch(link, miss, base, side, base in self.moves)
        return k, X

    def paired_corners(self, x, y, A, B):
        """Find the opposite hosts for three strict moves at a shared base."""

        def ok(u, v, z, w):
            row = [self.det(z, w, r, s) for r, s in ((self.p, u), (u, v), (v, self.p))]
            return min(row) > 0 or max(row) < 0

        if not ok(A, B, x, y):
            return None
        for a, b in ((A, B), (B, A)):
            (r,) = [v for i in self.E[key(x, a)] for v in self.D[i] if v not in (x, A, B)]
            (s,) = [v for i in self.E[key(y, b)] for v in self.D[i] if v not in (y, A, B)]
            if len({self.p, x, y, A, B, r, s}) == 7 and ok(x, a, y, r) and ok(y, b, x, s):
                return a, b, r, s
        return None

    def groups(self, c, X, pair_color=None):
        bybase = defaultdict(list)
        for x in X:
            if X[x].base:
                bybase[X[x].base].append(x)
        L = []
        for x, S in X.items():
            if S.base is None:
                L.append(Group((x,), None, 0))
                continue
            if S.side or S.central:
                conflict = None if all(X[y].side for y in bybase[S.base]) else S.base
                L.append(Group((x,), conflict, 1))
            for y in S.base:
                if y in X and y > x:
                    assert X[y].base and x in X[y].base and c[x] != c[y]
                    L.append(Group((x, y), None, 0))
        if pair_color is not None:
            for base, sites in bybase.items():
                if len(sites) != 2:
                    continue
                x, y = sites
                if c[x] != pair_color and self.paired_corners(x, y, *base):
                    L.append(Group((x, y), None, 3))
        return sorted(L, key=lambda g: (g.cost, -len(g.sites), g.sites))

    def solve(self, c, details=False, pair_color=None, *, allowed=None):
        """Minimize cost for an optional subset of sites and one repair color."""
        if pair_color not in (None, 0, 1):
            raise ValueError("Use 0, 1 or None for pair_color")
        k, X = self.analyze(c, allowed)
        L = self.groups(c, X, pair_color)
        start = tuple(range(k))
        links = set(S.link for S in X.values())
        test = start
        for a, b in links:
            test = relink(test, a, b) or test
        if len(set(test)) > 1:
            return None

        # Small-graph exact parity-group enumeration. The polynomial theorem
        # uses weighted graphic matroid parity, not this search implementation.
        @lru_cache(None)
        def visit(labels, used):
            if len(set(labels)) == 1:
                return (0, ())
            allowed = defaultdict(list)
            for g in L:
                if g.conflicts in used:
                    continue
                alt = labels
                ends = set()
                for v in g.sites:
                    a, b = X[v].link
                    ends.update((labels[a], labels[b]))
                    alt = relink(alt, a, b)
                    if alt is None:
                        break
                if alt is None:
                    continue
                for i in ends:
                    allowed[i].append((g, alt))
            if len(allowed) < len(set(labels)):
                return None
            best = None
            for g, alt in min(allowed.values(), key=len):
                if best and best[0] <= g.cost:
                    continue
                seen = used | {g.conflicts} if g.conflicts else used
                v = visit(alt, seen)
                if v is not None:
                    item = (g.cost + v[0], (g,) + v[1])
                    if best is None or item[0] < best[0]:
                        best = item
            return best

        ans = visit(start, frozenset())
        if ans is None:
            return None
        cost, groups = ans
        selected = {x for g in groups for x in g.sites}
        assert len(selected) == k - 1
        return (cost, selected, groups, X) if details else (cost, selected)

    @staticmethod
    def toggle(c, I):
        return {x: c[x] ^ (x in I) for x in c}

    def build(self, c, selected, *, joint=()):
        """Expand a tree. Each pair in joint requests a shared-base repair.

        Entries in moves are disk edges. Process them in the listed order.
        One-color selections from solve are connected. For a prescribed list
        using both colors, reject a disconnected reconnection.
        """
        k, X = self.analyze(c)
        selected = set(selected)
        if len(selected) != k - 1 or not selected <= X.keys():
            raise ValueError("Expected a spanning tree of candidates")
        labels = tuple(range(k))
        for v in selected:
            labels = relink(labels, *X[v].link)
            if labels is None:
                raise ValueError("Selected links contain a cycle")

        final = self.toggle(c, selected)
        graph = self.contour(final)
        assert len(set(components(graph).values())) == 1
        lost = set(range(len(self.D))) - graph.keys()
        consumed = set()
        visits = []
        moves = []
        extra = 0
        p = self.p

        def neighbor(i, e):
            (j,) = [j for j in self.E[e] if j != i]
            assert j in graph
            return j

        # Reconnect the two visits of each specified shared base.
        for pair in joint:
            x, y = sorted(pair)
            if x == y or not {x, y} <= selected:
                raise ValueError("A joint repair needs two selected sites")
            u, v = X[x].miss, X[y].miss
            if not {u, v} <= lost or X[x].base != X[y].base:
                raise ValueError("The omissions must share their base")
            base = X[x].base
            corners = self.paired_corners(x, y, *base)
            if corners is None:
                raise ValueError("No strict three-flip replacement here")
            A, B, r, s = corners
            old = {u, v, neighbor(u, key(x, A)), neighbor(v, key(y, B))}
            if len(old) != 4 or not consumed.isdisjoint(old):
                raise ValueError("Overlapping shared-base replacements")
            consumed.update(old)
            moves.extend((base, key(x, A), key(y, B)))
            extra += 3
            visits.append((key(x, r), key(y, s), [key(p, x, y, r), key(p, x, y, s)]))
            visits.append(
                (
                    key(A, r),
                    key(B, s),
                    [
                        key(p, A, y, r),
                        key(x, A, y, r),
                        key(x, y, A, B),
                        key(y, B, x, s),
                        key(p, B, x, s),
                    ],
                )
            )

        # Expand an ordinary host or keep its original cone.
        hosts = {}
        for x in sorted(selected):
            t = X[x]
            if t.miss not in lost or t.miss in consumed:
                continue
            e = t.side[0] if t.side else t.base
            if e not in self.moves or not any(j in graph for j in self.E[e]):
                raise ValueError("No ordinary exchange at this omission")
            assert t.miss in self.E[e] and consumed.isdisjoint(self.E[e])
            hosts[neighbor(t.miss, e)] = e
            consumed.update(self.E[e])
            moves.append(e)
            extra += int(self.moves[e][-1])
        assert lost <= consumed
        for i in graph:
            if i in consumed and i not in hosts:
                continue
            first, last = [e for e in combinations(self.D[i], 2) if final[e[0]] != final[e[1]]]
            if i not in hosts:
                cells = [key(p, *self.D[i])]
            else:
                a, b = hosts[i]
                x, y, strict = self.moves[a, b]
                (start,) = set(first) & {a, b}
                (end,) = set(last) & {a, b}
                assert start != end
                cells = [key(p, start, x, y)]
                if strict:
                    cells.append(key(a, b, x, y))
                cells.append(key(p, end, x, y))
            visits.append((first, last, cells))

        # A contact is a disk edge standing for the whole face through p.
        at = defaultdict(list)
        for i, (a, b, cells) in enumerate(visits):
            assert a != b and {p, *a} <= set(cells[0]) and {p, *b} <= set(cells[-1])
            at[a].append(i)
            at[b].append(i)
        marks = self.rim_marks(c)
        assert set(at) == {e for e in self.E if final[e[0]] != final[e[1]]}
        assert all(len(at[e]) == len(self.E[e]) for e in at)
        edge = start = marks[0] if marks else visits[0][0]
        i = at[edge][0]
        order = []
        seen = set()
        while i not in seen:
            seen.add(i)
            a, b, cells = visits[i]
            if edge == a:
                order.extend(cells)
                edge = b
            else:
                assert edge == b
                order.extend(reversed(cells))
                edge = a
            if len(at[edge]) == 1:
                break
            (i,) = [j for j in at[edge] if j != i]
        if len(seen) != len(visits):
            raise ValueError("The chosen replacements split the contour")
        assert all(len(set(a) & set(b)) == 3 for a, b in zip(order, order[1:]))
        if marks:
            assert edge == marks[1]
            for t, e in zip((order[0], order[-1]), marks):
                assert {p, *e} <= set(t)
        else:
            assert edge == start and len(set(order[0]) & set(order[-1])) == 3
        assert len(order) == len(set(order)) == len(self.D) + extra
        assert all(self.det(*t) != 0 for t in order)
        assert sum(abs(self.det(*t)) for t in order) == sum(
            abs(self.det(p, *t)) for t in self.D
        )
        return dict(
            color1=sorted(x for x in c if c[x]),
            initial=k,
            switches=sorted(selected),
            moves=moves,
            marks=marks,
            order=order,
        )
