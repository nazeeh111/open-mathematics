"""Geometry routines from the companion verify-example.py. Python 3.10+."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
F, P = 17, 26


def read(name):
    return (HERE / name).read_text(encoding="ascii")


def surface():
    """Recover the primal triangle labels from the order-48 rotation."""
    row, = (s for s in read("catalogue.txt").splitlines()
            if s.split()[:2] == ["36070", "48"])
    data = list(map(int, row.split()[2:]))
    assert len(data) == 144 and all(0 <= j < 48 for j in data)
    rot = [data[k:k+3] for k in range(0, 144, 3)]
    site = {}
    count = 0
    for i, nbr in enumerate(rot):
        assert len(set(nbr)) == 3 and i not in nbr
        for j in nbr:
            if (i, j) in site:
                continue
            a, b = i, j
            while (a, b) not in site:
                site[a, b] = count
                k = rot[b].index(a)
                a, b = b, rot[b][(k+1) % 3]
            assert (a, b) == (i, j)
            count += 1
    assert count == P and len(site) == 144
    tri = [frozenset(site[i, j] for j in nbr) for i, nbr in enumerate(rot)]
    for i, t in enumerate(tri):
        assert len(t) == 3
        assert {j for j, u in enumerate(tri) if len(t & u) == 2} == set(rot[i])
    assert tri[F] == {7, 9, 10} and rot[F] == [11, 22, 12]
    return tri, rot[F]


class Geometry:
    def __init__(self, points):
        self.points = points

    def det(self, i, j, k, l):
        x, y, z = self.points[i]
        (a, b, c), (d, e, f), (g, h, q) = [
            (u-x, v-y, w-z) for u, v, w in
            (self.points[j], self.points[k], self.points[l])]
        return a*(e*q-f*h) + b*(f*g-d*q) + c*(d*h-e*g)

    def hull(self, n):
        """Enumerate supporting triples. Both hulls must be simplicial."""
        facets = set()
        for t in combinations(range(n), 3):
            values = [self.det(*t, x) for x in range(n) if x not in t]
            if min(values) >= 0 or max(values) <= 0:
                assert 0 not in values
                facets.add(frozenset(t))
        assert frozenset().union(*facets) == set(range(n))
        return facets

    def volume6(self, cells):
        values = [abs(self.det(*t)) for t in cells]
        assert all(values)
        return sum(values)

    def exchange(self, mesh, i, j, first):
        """Check strict piercing and label outputs by omitted common vertex."""
        u, v = mesh.pop(i), mesh.pop(j)
        a, b, c = sorted(u & v)
        x, = u - v
        y, = v - u
        assert self.det(a, b, c, x) * self.det(a, b, c, y) < 0
        r, s, t = [self.det(x, y, k, l) for k, l in [(a, b), (b, c), (c, a)]]
        assert r*s > 0 and r*t > 0
        for index, w in enumerate((a, b, c), first):
            assert index not in mesh
            mesh[index] = (u | v) - {w}

    @cache
    def bary(self, t, x):
        """Barycentric coordinates of x in t scaled by |det t|."""
        sign = 1 if self.det(*t) > 0 else -1
        return [sign * self.det(*t[:i], x, *t[i+1:]) for i in range(4)]

    def clip(self, u, v):
        """Intersect each edge of u with v using its four affine inequalities."""
        t = tuple(sorted(v))
        for x, y in combinations(u, 2):
            if x in v and y in v:
                continue
            low, high = 0, 1
            for a, b in zip(self.bary(t, x), self.bary(t, y)):
                # Along xy require a + (b-a) s >= 0.
                if a < 0 and b < 0:
                    low, high = 1, 0
                    break
                if a < 0:
                    low = max(low, Fraction(-a, b-a))
                if b < 0:
                    high = min(high, Fraction(a, a-b))
            if x in v:
                assert low == high == 0
            elif y in v:
                assert low == high == 1
            else:
                assert low > high


def check_walks(mesh, tri, nbr, walks):
    assert len(walks) == 3
    for skip, row in zip(nbr, walks):
        missing, *path = row
        assert missing == skip
        assert len(path) == len(mesh) and set(path) == set(mesh)
        for a, b in zip(path, path[1:]):
            assert len(mesh[a] & mesh[b]) == 3
        for endpoint, j in zip((path[0], path[-1]), (k for k in nbr if k != skip)):
            assert ((tri[F] & tri[j]) | {P}) <= mesh[endpoint]
