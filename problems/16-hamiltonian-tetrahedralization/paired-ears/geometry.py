"""Exact checks for Paired ears. Python 3.10+, standard library.
Run with assertions enabled.  Coordinates are integral or rational.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import lcm
from functools import lru_cache


def cell(*labels):
    assert len(set(labels)) == len(labels)
    return tuple(sorted(labels))


def det(x, y, z):
    return sum(x[i] * (y[i-2]*z[i-1] - y[i-1]*z[i-2]) for i in range(3))


def orientation(p, q, r, s):
    return det(*[tuple(b-a for a, b in zip(p, t)) for t in (q, r, s)])


class Exact:
    def __init__(self, points):
        scale = lcm(*(x.denominator for p in points for x in p))
        self.pts = [tuple(int(scale*x) for x in p) for p in points]
        self.ids = tuple(range(len(points)))
        self.scale = scale
        self.vol = {t: orientation(*(self.pts[i] for i in t))
                    for t in combinations(self.ids, 4)}

    @lru_cache(maxsize=None)
    def side(self, f, v):
        if v in f:
            return 0
        return self.vol[cell(*f, v)] * (-1)**sum(i > v for i in f)

    def facets(self):
        result = set()
        for f in combinations(self.ids, 3):
            d = [self.side(f, i) for i in self.ids]
            if min(d) == 0 or max(d) == 0:
                result.add(tuple(i for i, x in enumerate(d) if x == 0))
        assert all(len(g) < len(self.ids) for g in result)
        # A vertex is the intersection of the containing facets.
        for v in self.ids:
            assert set.intersection(*(set(g) for g in result if v in g)) == {v}
        return result

    def boundary(self, mesh):
        incidence = defaultdict(list)
        for t in mesh:
            assert self.vol[t] and len(set(t)) == 4
            for i in range(4):
                f = t[:i]+t[i+1:]
                incidence[f].append(self.side(f, t[i]))
        for signs in incidence.values():
            assert len(signs) == 1 or (len(signs) == 2 and min(signs) < 0 < max(signs))
        return {f: (s[0] > 0) for f, s in incidence.items() if len(s) == 1}

    def volume6(self, mesh):
        return Q(sum(abs(self.vol[t]) for t in mesh), self.scale**3)

    def cut(self, a, b, t):
        """Closed parameter interval where ab meets tetrahedron t, or None."""
        lo, hi = Q(0), Q(1)
        for k, i in enumerate(t):
            f = t[:k]+t[k+1:]
            s = 1 if self.side(f, i) > 0 else -1
            x, y = s*self.side(f, a), s*self.side(f, b)
            if max(x, y) < 0:
                return None
            if x < 0:
                lo = max(lo, Q(-x, y-x))
            elif y < 0:
                hi = min(hi, Q(x, x-y))
        return (lo, hi) if lo <= hi else None

    def compatible(self, t, u):
        # Every vertex of a tetrahedron intersection lies on an edge
        # of at least one of the two tetrahedra.
        for a, b in ((t, u), (u, t)):
            for x, y in combinations(a, 2):
                positions = tuple(i for i, v in enumerate((x, y)) if v in b)
                expected = (positions[0], positions[-1]) if positions else None
                if self.cut(x, y, b) != expected:
                    return False
        return True

    def verify(self, mesh, whole=False):
        assert mesh and len(mesh) == len(set(mesh))
        boundary = self.boundary(mesh)
        assert all(self.compatible(t, u) for t, u in combinations(mesh, 2))
        if whole:
            assert set().union(*map(set, mesh)) == set(self.ids)
            hull = self.facets()
            assert len(boundary) == 2*len(self.ids)-4
            assert all(any(set(f) <= set(g) for g in hull) for f in boundary)
            # The vertex average of the whole configuration is strictly inside.
            s = sum(abs(sum(self.side(f, v) for v in self.ids)) for f in boundary)
            assert self.volume6(mesh) == Q(s, len(self.ids)*self.scale**3)
        return boundary


def circuit(order):
    return all(len(set(a) & set(b)) == 3 for a, b in zip(order[-1:]+order[:-1], order))


def obstruction():
    g = Exact([(0, 0, -6), (0, 0, 7), (-1, -5, 6),
               (1, -5, -5), (4, 6, 3), (-6, 1, -7)])
    assert all(g.vol.values())
    assert g.facets() == {cell(*map(int, s)) for s in
                          "034 035 045 124 125 145 234 235".split()}
    fan = [cell(0, 1, a, b) for a, b in ((2, 3), (3, 4), (4, 5), (5, 2))]
    assert circuit(fan)
    shell = g.verify(fan)
    full = fan + [cell(0, 2, 3, 5), cell(1, 2, 3, 4)]
    g.verify(full, True)
    # A traversal of the whole hull keeps the rigid four-cell submesh.
    order = next(p for p in permutations(full) if circuit(p))
    assert circuit(order)

    tests = [(2, 4, 3, Q(5, 18), (-51, 194, 91), 234),
             (3, 5, 2, Q(10, 41), (483, -327, 377), 533)]
    for a, b, i, t, numer, denom in tests:
        assert sum(numer) == denom and min(numer) < 0 < numer[2]
        for j in range(3):
            p = (1-t)*g.pts[a][j]+t*g.pts[b][j]
            q = sum(Q(k, denom)*g.pts[v][j] for v, k in zip((0, 1, i), numer))
            assert p == q
        # Independent of the angular-sector argument.
        assert all(not (z and z[0] <= t <= z[1])
                   for z in (g.cut(a, b, s) for s in fan))

    # Exhaust all 2^15 subsets by six-volume, shell, and compatibility.
    tet = tuple(g.vol)
    target = sum(abs(g.vol[q]) for q in fan)
    accepted = []
    for k in range(1, len(tet)+1):
        for part in combinations(tet, k):
            if sum(abs(g.vol[q]) for q in part) != target:
                continue
            if not all(g.compatible(t, u) for t, u in combinations(part, 2)):
                continue
            if g.boundary(part) == shell:
                accepted.append(set(part))
    assert accepted == [set(fan)]
    print("Four-sector example, only one filling. Whole-hull cycle")
    print(*("".join(map(str, t)) for t in order))


def insert(points, faces):
    """Move a point in the common face radially out from the origin."""
    old = Exact(points)
    fs = old.facets()
    assert set(faces) <= fs
    common = set.intersection(*map(set, faces))
    assert len(common) == (3 if len(faces) == 1 else 2)
    ctr = [Q(sum(points[v][j] for v in common), len(common)) for j in range(3)]
    support = []
    for ring in fs:
        a, b, c = (points[i] for i in ring[:3])
        sign = orientation(a, b, c, (0, 0, 0))
        assert sign
        support.append((a, b, c, sign * (-1 if ring in faces else 1)))
    for m in range(4, 100):
        p = tuple((1+Q(1, 2**m))*x for x in ctr)
        if all(orientation(a, b, c, p)*s > 0 for a, b, c, s in support):
            label = len(points)
            points.append(p)
            new = Exact(points).facets()
            edges = defaultdict(int)
            for f in faces:
                for e in combinations(f, 2):
                    edges[e] += 1
            assert new == (fs-set(faces)) | {cell(*e, label) for e, k in edges.items() if k == 1}
            return label, m
    raise ValueError("The search bound did not suffice.")


def route(x, y, ring, r, w):
    """Triangulate from the specified side to the closing side."""
    line = list(ring)
    triangles = []
    while len(line) > 3:
        j = r if r else 1
        triangles.append(cell(*line[j-1:j+2]))
        del line[j]
        r = max(0, r-1)
    if len(line) == 3:
        triangles.append(cell(*line))
    triangles.append(cell(ring[0], ring[-1], w))
    return ([cell(x, *t) for t in triangles] +
            [cell(y, *t) for t in reversed(triangles)])


def example():
    points = [(0, 0, -6), (0, 0, 6), (4, 0, 0), (3, 3, 3),
              (0, 4, 0), (-4, 0, 0), (0, -4, 0)]
    g = Exact(points)
    quad = (0, 2, 3, 4)
    assert quad in g.facets()
    rim = [2, 3, 4, 5, 6]
    core = [cell(0, 1, a, b) for a, b in zip(rim, rim[1:]+rim[:1])]
    assert circuit(core)
    g.verify(core, True)
    old = core[:2]
    new = core[:2]
    patches = []
    schedule = []
    for x, y, left, right in ((4, 5, 0, 0), (5, 6, 1, 2), (6, 2, 3, 1)):
        R = [0, 1]
        for side, repeat in ((0, left), (-1, right)):
            for _ in range(repeat):
                i, t = insert(points, (cell(x, y, R[side]),))
                schedule.append(t)
                R.insert(0 if side == 0 else len(R), i)
        w, t = insert(points, (cell(x, y, R[0]), cell(x, y, R[-1])))
        schedule.append(t)
        fan = [cell(x, y, a, b) for a, b in zip(R+[w], R[1:]+[w, R[0]])]
        span = route(x, y, R, left, w)
        assert set((x, 0, 1)) <= set(span[0]) and set((y, 0, 1)) <= set(span[-1])
        assert circuit(fan) and len(span) == 2*(len(R)-1)
        patches.append((fan, span))
        old.extend(fan)
        new.extend(span)
    g = Exact(points)
    assert len(points) == 17 and len(old) == 18 and len(new) == 22
    assert [f for f in g.facets() if len(f) > 3] == [quad]
    for fan, span in patches:
        assert g.verify(fan) == g.verify(span)
        assert g.volume6(fan) == g.volume6(span)
    assert g.verify(old, True) == g.verify(new, True)
    assert g.volume6(old) == g.volume6(new) and circuit(new)
    print("Three simultaneous replacements. Exponents", *schedule)
    print("Vertices", len(points), "old cells", len(old), "new cells", len(new))
    print("Six-volume", g.volume6(old))
    print("Hamiltonian cycle checked on the new mesh.")



def alternating():
    data = [(0, 0, 10), (4, 0, 4), (5, 3, 2), (3, 5, 2),
            (0, 4, 2), (-1, -2, 26), (12, 13, 55)]
    points = [(0, 0, 0)] + [tuple(Q(k, h) for k in (x, y, 1)) for x, y, h in data]

    def cells(*labels):
        return [cell(*map(int, word)) for word in labels]

    base = cells("123", "134", "145")
    lateral = cells("012", "023", "034", "045", "015")
    stages = [list(range(1, 6)), list(range(6)), list(range(7)), list(range(8))]
    faces = []
    for names in stages:
        local = Exact([points[i] for i in names])
        assert all(local.vol.values())
        faces.append({tuple(names[i] for i in f) for f in local.facets()})
    assert faces[0]-faces[1] == set(base)
    assert faces[1]-faces[0] == set(lateral)
    assert faces[1]-faces[2] == set(cells("012", "015"))
    assert faces[2]-faces[3] == set(cells("023", "034", "045"))
    x = cells("0126", "0156")
    z = cells("0237", "0347", "0457")
    cap = cells("0123", "0134", "0145")
    order = (cells("1236", "0236") + z + cells("0145", "0156", "0136", "0134"))
    core = cells("1345", "1235")
    g = Exact(points)
    old = x+z+cap+core
    new = order+core
    assert g.verify(old, True) == g.verify(new, True)
    assert g.volume6(old) == g.volume6(new)
    assert set(old)-set(new) == set(cells("0123", "0126"))
    assert g.verify(cells("0123", "0126")) == g.verify(cells("1236", "0236", "0136"))
    assert circuit(new)
    assert set(base[0]) <= set(order[0]) and set(base[1]) <= set(order[-1])
    # The two end triangles have both lateral faces marked. This forces
    # both diagonals off. The middle triangle has no marked lateral side.
    assert not any(1 <= 2+a <= 2 and 1 <= 2+b <= 2 and 1 <= a+b <= 2
                   for a in (0, 1) for b in (0, 1))
    print("Alternating example, 10 to 11 cells. Endpoint and cycle tests passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    obstruction()
    alternating()
    example()
