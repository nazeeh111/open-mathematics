"""Verify the exact marked example. Python 3.10+, standard library."""
from ast import literal_eval
from collections import Counter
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

    def certify(self, mesh, boundary, size):
        assert len(mesh) == len(set(mesh.values())) == 49
        count = Counter(frozenset(f) for t in mesh.values() for f in combinations(t, 3))
        assert set(count.values()) == {1, 2}
        assert {f for f in count if count[f] == 1} == boundary
        assert self.volume6(mesh.values()) == size
        for u, v in combinations(mesh.values(), 2):
            self.clip(u, v)
            self.clip(v, u)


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


def panel(geo, offset):
    """Check all projected triple signs in the diagram, scaled by five."""
    drawing = {4: (5, 10), 7: (0, 0), 9: (40, -25), 12: (20, offset), 15: (30, 0)}
    for i, j, k in combinations(drawing, 3):
        (x, y), (u, v), (w, z) = drawing[i], drawing[j], drawing[k]
        a = (u-x)*(z-y) - (w-x)*(v-y)
        b = geo.det(i, j, k, P)
        assert (a == b == 0) or a*b > 0


def replay(points, tri, nbr, certificate, expected, offset=None):
    # Clear the common denominator of the coordinates at the transition.
    scale = points[P][1].denominator
    geo = Geometry([(x*scale, int(y*scale), z*scale) for x, y, z in points])
    assert all(a == b*scale for u, v in zip(geo.points, points) for a, b in zip(u, v))
    zero = [t for t in combinations(range(27), 4) if not geo.det(*t)]
    assert zero == ([(7, 12, 15, P)] if offset == 0 else [])
    if offset is not None:
        panel(geo, offset)
    assert geo.hull(P) == set(tri)
    boundary = geo.hull(P+1)
    marks = {(tri[F] & tri[j]) | {P} for j in nbr}
    assert boundary == (set(tri) - {tri[F]}) | marks
    original = {i: t | {P} for i, t in enumerate(tri) if i != F}
    size = geo.volume6(original.values())
    mesh = original.copy()
    for i, pair in enumerate(certificate[:2]):
        assert len(pair) == 2
        geo.exchange(mesh, *pair, 48 + 3*i)
    loss = len(set(original.values()) - set(mesh.values()))
    assert loss == expected
    geo.certify(mesh, boundary, size)
    check_walks(mesh, tri, nbr, certificate[2:])
    apex = ", ".join(map(str, points[P]))
    print(f"apex ({apex}), 6V={Fraction(size, scale**3)}, loss={loss}")


def main():
    tri, nbr = surface()
    points = literal_eval(read("coord-3.txt"))
    assert len(points) == 27 and points[P] == (0, 0, 20000)
    assert all(len(q) == 3 and all(type(x) is int for x in q) for q in points)
    assert all(z <= 0 for _, _, z in points[:P])
    rows = [list(map(int, x.split())) for line in read("example.txt").splitlines()
            if (x := line.partition("#")[0].strip())]
    assert len(rows) == 10
    four, three = rows[:5], rows[5:]
    lo, hi = [points[:P] + [(1000, y, 1)] for y in (1874, 1875)]
    left, right = Geometry(lo), Geometry(hi)
    changes = [t for t in combinations(range(27), 4) if left.det(*t)*right.det(*t) <= 0]
    assert changes == [(7, 12, 15, P)]
    a, b = left.det(*changes[0]), right.det(*changes[0])
    assert (a, b) == (3268592, -2085766)
    root = 1874 + Fraction(a, a-b)
    print("Record 36070 of order 48, F=17")
    replay(points, tri, nbr, four, 4)
    replay(lo, tri, nbr, four, 4, offset=-3)
    replay(points[:P] + [(1000, root, 1)], tri, nbr, four, 4, offset=0)
    replay(hi, tri, nbr, three, 3, offset=3)
    print("Each mesh passed checks on 49 cells, 1176 pairs and 3 marked paths.")


if __name__ == "__main__":
    main()
