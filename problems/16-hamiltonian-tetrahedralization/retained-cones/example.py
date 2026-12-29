"""Exact spatial example and counts for k=3, r=1.

No libraries besides the Python standard library and the companion check.py.
All spatial coordinates are generated in memory as integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd

from check import H02, H23, HS, S, ROOT_TURNS, Sphere, check, edge


def solve_integer(A):
    # Fraction-free elimination, with the two right hand sides appended.
    n = len(A)
    d = 1
    for k in range(n-1):
        p = A[k][k]
        assert p > 0
        for i in range(k+1, n):
            z = A[i][k]
            for j in range(k+1, n+2):
                A[i][j], r = divmod(p*A[i][j]-z*A[k][j], d)
                assert not r
        d = p
    den = A[-1][n-1]
    assert den > 0
    for i in range(n-1, -1, -1):
        for m in (n, n+1):
            q = den*A[i][m]-sum(A[j][m]*A[i][j] for j in range(i+1, n))
            A[i][m], r = divmod(q, A[i][i])
            assert not r
    return den, [tuple(r[-2:]) for r in A]


def positions(s):
    x, y, z = sorted(s.t[s.opening])
    inside = sorted(s.sites-{x, y, z})
    def w(i, j):
        a, b = edge(i, j)
        return 1+(5*a+7*b+a*b) % 17

    def row(i):
        h = sum(w(i, j) for j in s.nb[i])
        return [h if i == j else (-w(i, j) if j in s.nb[i] else 0)
                for j in inside+[y, z]]
    A = [row(i) for i in inside]
    for r in A:
        r[-2], r[-1] = -r[-2], -r[-1]
    den, sol = solve_integer(A)
    P = {x: (0, 0), y: (den, 0), z: (0, den)}
    P.update(zip(inside, sol))
    for i in inside:
        for d in (0, 1):
            assert not sum(w(i, j)*(P[j][d]-P[i][d]) for j in s.nb[i])

    def value(q, i):
        a, b, c = q
        u, v = P[i]
        return a*u+b*v+c

    # Raise the supporting plane by a positive multiple of the side equation.
    planes = {0: (0, 0, 0)}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in s.adj[i]-{s.opening}:
            a, b = sorted(s.t[i] & s.t[j])
            k, = s.t[j]-s.t[i]
            u, v = P[a]
            U, V = P[b]
            line = (v-V, U-u, u*V-v*U)
            t = value(line, k)
            assert t
            m = w(a, b)*(1 if t > 0 else -1)
            q = tuple(f+m*g for f, g in zip(planes[i], line))
            if j not in planes:
                planes[j] = q
                stack.append(j)
            assert planes[j] == q
    assert set(planes) == s.nodes-{s.opening}
    h = {}
    for i, q in planes.items():
        for v in s.t[i]:
            h.setdefault(v, value(q, v))
            assert h[v] == value(q, v)
    for i, q in planes.items():
        assert all(h[v] > value(q, v) for v in s.sites-s.t[i])
    # Subtract the plane of the three rim points, clearing its denominator.
    H = {v: den*(h[v]-h[x])-(h[y]-h[x])*u-(h[z]-h[x])*t
         for v, (u, t) in P.items()}
    factor = gcd(*H.values())
    H = {v: a//factor for v, a in H.items()}
    assert max(H.values()) == 0 and all(H[v] < 0 for v in inside)
    p = len(P)
    Q = [(*P[v], H[v]) for v in range(p)]
    Q.append((den//3, den//3, 1-16*min(H.values())))
    return Q


def vector(a, b):
    return tuple(x-y for x, y in zip(a, b))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


class Geometry:
    def __init__(self, s):
        self.s = s
        self.q = positions(s)
        self.p = p = len(self.q)-1
        self.cones = [t | {p} for t in s.t]
        self.boundary = {t for i, t in enumerate(s.t) if i != s.opening}
        self.boundary.update(frozenset((p, a, b))
                             for a, b in combinations(s.t[s.opening], 2))
        for t in s.t:
            a, b, c = sorted(t)
            signs = {self.sign(a, b, c, v) for v in s.sites-t}
            inside, = signs
            assert inside and self.sign(a, b, c, p) == (
                -inside if t == s.t[s.opening] else inside)
        for t in self.boundary:
            a, b, c = sorted(t)
            signs = {self.sign(a, b, c, v) for v in (s.sites | {p})-t}
            inside, = signs
            assert inside
        print("vertices", len(self.q), "maximum coordinate bits",
              max(abs(c).bit_length() for q in self.q for c in q))

    @lru_cache(None)
    def plane(self, a, b, c):
        x, y, z = self.q[a], self.q[b], self.q[c]
        normal = cross(vector(y, x), vector(z, x))
        return tuple(dot(normal, vector(t, x)) for t in self.q)

    def det(self, a, b, c, d):
        return self.plane(a, b, c)[d]

    def sign(self, a, b, c, d):
        z = self.det(a, b, c, d)
        return (z > 0)-(z < 0)

    def free(self, i, j):
        if self.s.opening in (i, j):
            return False
        x, y = self.s.t[i], self.s.t[j]
        a, b = sorted(x & y)
        c, = x-y
        d, = y-x
        return self.sign(self.p, c, d, a)*self.sign(self.p, c, d, b) < 0

    def exchange(self, i, j):
        x, y = self.s.t[i], self.s.t[j]
        a, b = sorted(x & y)
        c, = x-y
        d, = y-x
        five = x | y | {self.p}
        new = tuple(five-{v} for v in (a, self.p, b))
        assert self.free(i, j) and all(self.det(*sorted(t)) for t in new)
        assert sum(abs(self.det(*sorted(t))) for t in new) == sum(
            abs(self.det(*sorted(t))) for t in (self.cones[i], self.cones[j]))
        return new

    def selected(self, h):
        # A single common choice in the rotated middle disk.
        j = 4*h+2
        center = self.s.maps[j][10]
        for v in sorted(self.s.nb[center]):
            a, b = sorted(self.s.edges[edge(center, v)])
            if self.free(a, b):
                local = {a-self.s.starts[j], b-self.s.starts[j]}
                assert H02 & local and H23 & local
                return a, b
        raise AssertionError("no free spoke")

    def verify_mesh(self, cells):
        assert len(set(cells)) == len(cells)
        faces = Counter()
        volume = 0
        equations = []
        for t in cells:
            u = sorted(t)
            v = self.det(*u)
            assert v
            volume += abs(v)
            q = []
            for x in u:
                f = t-{x}
                faces[f] += 1
                eq = self.plane(*sorted(f))
                q.append(eq if eq[x] > 0 else tuple(-a for a in eq))
            equations.append(q)
        assert set(faces.values()) <= {1, 2}
        assert {f for f, v in faces.items() if v == 1} == self.boundary
        assert volume == sum(abs(self.det(*sorted(t))) for i, t in enumerate(self.cones)
                             if i != self.s.opening)

        # Clip both sets of edges by the other tetrahedron's halfspaces.
        def clip(t, other, eqns):
            if any(all(q[x] < 0 for x in t-other) and all(q[x] == 0 for x in t & other)
                   for q in eqns):
                return
            for x, y in combinations(t, 2):
                if x in other and y in other:
                    continue
                low, L, high, H = 0, 1, 1, 1
                for q in eqns:
                    u, v = q[x], q[y]
                    if u < 0 and v < 0:
                        break
                    if u < 0 and (-u)*L > low*(v-u):
                        low, L = -u, v-u
                    if v < 0 and u*H < high*(u-v):
                        high, H = u, u-v
                else:
                    assert (low*H > high*L or (x in other and high == 0)
                            or (y in other and low == L))
        for i, j in combinations(range(len(cells)), 2):
            clip(cells[i], cells[j], equations[j])
            clip(cells[j], cells[i], equations[i])
        return len(cells)*(len(cells)-1)//2

    def replay(self, marked):
        s, k, p = self.s, self.s.k, self.p
        selected = {h: self.selected(h) for h in range(0 if marked else 2, k)}
        changes = {a: self.exchange(*pair) for pair in selected.values() for a in pair}
        cells = [self.cones[i] for i in s.nodes-{s.opening} if i not in changes]
        for a, b in selected.values():
            cells.extend(changes[a])
        assert len(changes) == 2*len(selected)
        tests = self.verify_mesh(cells)
        def choose(h, holes):
            base = s.starts[4*h+2]
            return min(q-base for q in selected[h] if q-base in holes)
        for turn in ROOT_TURNS if marked else (False,):
            order, lost = s.lift(turn, choose, not marked)
            if marked:
                j = order.index(s.opening)
                order = order[j+1:]+order[:j]
            visits = []
            for i in order:
                if i not in changes:
                    visits.append(self.cones[i])
                else:
                    first, mid, last = changes[i]
                    if len(first & visits[-1]) != 3:
                        first, last = last, first
                    visits += [first, mid, last]
            assert len(visits) == len(cells) and set(visits) == set(cells)
            assert all(len(a & b) == 3 for a, b in zip(visits, visits[1:]))
            if marked:
                ends = {frozenset(t & self.cones[s.opening]) for t in (visits[0], visits[-1])}
                used = s.adj[s.opening]-{s.starts[4*k]+turn}
                assert ends == {self.cones[u] & self.cones[s.opening] for u in used}
        print("marked" if marked else "free", "changed pairs", list(selected.values()),
              "cells", len(cells), "intersection tests", tests)
        return tests


def labels(g, h):
    s = g.s
    x, y = s.starts[4*h+1:4*h+3]
    both = range(x, y+20)
    out = {}
    for i in both:
        for j in s.adj[i]:
            if j <= i or j not in both or not g.free(i, j):
                continue
            left = {p-x for p in (i, j) if x <= p < x+20}
            right = {p-y for p in (i, j) if y <= p < y+20}
            allowed_left = (1 if left & H23 else 0) + (2 if left & H02 else 0)
            allowed_right = (1 if right & H02 else 0) + (2 if right & H23 else 0)
            assert not (allowed_left and allowed_right)
            if allowed_left or allowed_right:
                out[i, j] = allowed_left or 3, allowed_right or 3
    assert list(out.values()).count((3, 3)) >= 2
    return out


def optimize(g):
    k, r = g.s.k, g.s.r
    tables = [labels(g, h) for h in range(k)]
    def accept(a, b):
        # Bits 1 and 2 stand for upper and lower.
        return tuple(int(any((b & (1 << (i//3))) and
                             (a & (1 << ((j-1) ^ (r % 2)))) for i, j in points))
                     for points in ROOT_TURNS.values())

    def totals(counts):
        return [sum(v for t, v in counts.items() if t[i]) for i in range(3)] + \
               [counts[1, 1, 1]]

    states = Counter(tables[0].values())
    for t in tables[1:]:
        new = Counter()
        for (a, b), n in states.items():
            for c, d in t.values():
                if b & c:
                    new[a, d] += n
        states = new
    final = Counter()
    for (a, b), n in states.items():
        final[accept(a, b)] += n

    # For this small example test each pair list and enumerate binary row choices
    # directly, including the direction change on the last strip.
    reference = Counter()
    for entries in product(*(t.values() for t in tables)):
        mask = [0, 0, 0]
        for rows in product((0, 1), repeat=k+1):
            if all(a & (1 << u) and b & (1 << v)
                   for (a, b), u, v in zip(entries, rows, rows[1:])):
                ports = 3*rows[-1], 1+(rows[0] ^ (r % 2))
                for h, pairs in enumerate(ROOT_TURNS.values()):
                    if ports in pairs:
                        mask[h] = 1
        if any(mask):
            reference[tuple(mask)] += 1
    assert all(final[p] == reference[p] for p in final if any(p))
    assert totals(reference) == totals(final)
    for t in tables:
        print("local counts", [list(t.values()).count(p)
                               for p in ((3, 3), (1, 3), (2, 3), (3, 1), (3, 2))])
    counts = totals(final)
    if k == 2:
        # The additional even case changes only the count for turn 2.
        extra = []
        for h in (0, 7):
            base = g.s.starts[h]
            pairs = {edge(base+i, j) for i in HS for j in g.s.adj[base+i]
                     if base <= j < base+len(S) and g.free(base+i, j)}
            assert pairs
            extra.append(len(pairs))
        counts[0] += extra[0]*extra[1]
        print("extra turn-2 choices", extra)
    print("minimum-loss meshes by turn and common", counts)
    return counts


if __name__ == "__main__":
    check(__debug__)
    geo = Geometry(Sphere(3, 1))
    optimize(geo)
    a = geo.replay(True)
    b = geo.replay(False)
    print("checked", a+b, "cell pairs")
