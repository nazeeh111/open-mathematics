"""Audit a stand-alone mesh-and-path certificate without the construction code."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import argparse
import json

if not __debug__:
    raise SystemExit("Run without Python optimization")


def plane(a, b, c):
    def det(i, j, k):
        return (a[i]*(b[j]*c[k]-b[k]*c[j]) - a[j]*(b[i]*c[k]-b[k]*c[i])
                + a[k]*(b[i]*c[j]-b[j]*c[i]))
    return (-det(1, 2, 3), det(0, 2, 3), -det(0, 1, 3), det(0, 1, 2))


def dot(f, a):
    return f[0]*a[0]+f[1]*a[1]+f[2]*a[2]+f[3]*a[3]


def sign(d):
    return (d > 0)-(d < 0)


class Auditor:
    def __init__(self, points):
        self.points = points
        self.normals = {}
        for point in points:
            assert len(point) == 4 and point[-1] > 0
            assert all(type(v) is int for v in point)

    def normal(self, f):
        if f not in self.normals:
            self.normals[f] = plane(*(self.points[x] for x in f))
        return self.normals[f]

    def volume6(self, t):
        a, b, c, d = sorted(t)
        den = (self.points[a][3]*self.points[b][3]
               * self.points[c][3]*self.points[d][3])
        det = dot(self.normal((a, b, c)), self.points[d])
        assert det
        return Fraction(abs(det), den)

    def exclusions(self, path):
        """Open outside half-spaces of all tetrahedron facets, as bit sets."""
        both = {}
        answer = {}
        for cell in path:
            planes = []
            for f in combinations(sorted(cell), 3):
                x, = cell-set(f)
                plane = self.normal(f)
                if f not in both:
                    signs = [sign(dot(plane, y)) for y in self.points]
                    both[f] = {s: sum(1 << j for j, side in enumerate(signs) if side == s)
                               for s in (-1, 1)}
                planes.append((1 << x, both[f][-sign(dot(plane, self.points[x]))]))
            answer[cell] = planes
        return answer

    def separates(self, A, B):
        """Find an exact separating functional through the shared face.

        Sum weakly separating planes until every vertex outside the common
        face is strictly separated. Reject if this search does not succeed.
        """
        both = A & B
        L, R = A-B, B-A
        missing = L | R
        for X in combinations(sorted(L | R), 3-len(both)):
            f = tuple(sorted(X + tuple(both)))
            w = self.normal(f)
            signs = {z: sign(dot(w, self.points[z])) * (1 if z in L else -1)
                     for z in (L | R) - set(X)}
            if 1 in signs.values() and -1 in signs.values():
                continue
            missing = {z for z in missing if not signs.get(z)}
            if not missing:
                return True
        return False

    def shell(self, F, triangles, polygons):
        """Strict support at exactly the stated vertices, before and after stacking."""
        p = len(self.points)-1
        V = set(range(p))
        stars = {i: [] for i in V}
        active = set()
        for f in sorted(triangles):
            w = self.normal(f)
            vals = [sign(dot(w, t)) for t in self.points]
            signs = set(vals[:-1])-{0}
            assert len(signs) == 1, (f, signs)
            direction, = signs
            assert vals[p] == direction * (-1 if f == F else 1)
            zeros = frozenset(i for i, s in enumerate(vals) if not s)
            assert zeros == next((P for P in polygons if set(f) <= P), frozenset(f)), (f, zeros)
            active.add(zeros)
            for i in f:
                stars[i].append(zeros)
        for i, faces in stars.items():
            assert faces and set.intersection(*map(set, faces)) == {i}
        assert len(active) == 2*p-4-sum(len(P)-3 for P in polygons)
        for e in combinations(F, 2):
            f = tuple(sorted((*e, p)))
            vals = [dot(self.normal(f), t) for t in self.points]
            assert {i for i, v in enumerate(vals) if not v} == set(f)
            assert len({sign(v) for v in vals if v}) == 1


def audit(data, full=False):
    points = data["points"]
    p = len(points)-1
    F = tuple(data["opening"])
    sphere = {tuple(f) for f in data["sphere"]}
    flat = [frozenset(P) for P in data.get("facets", [])]
    if data.get("facet"):
        flat.append(frozenset(data["facet"]))
    assert all(len(P) >= 4 for P in flat)
    assert len(F) == 3 and F in sphere
    assert len(sphere) == 2*p-4
    assert all(tuple(sorted(set(t))) == t and len(t) == 3
               and all(0 <= x < p for x in t) for t in sphere)
    edge_inc = defaultdict(int)
    for t in sphere:
        for e in combinations(t, 2):
            edge_inc[e] += 1
    assert len(edge_inc) == 3*p-6 and set(edge_inc.values()) == {2}
    check = Auditor(points)
    check.shell(F, sphere, flat)
    path = [frozenset(t) for t in data["path"]]
    assert len(path) == len(set(path))
    assert all(len(t) == 4 and all(0 <= z <= p for z in t) for t in path)
    assert set.union(*(set(t) for t in path)) == set(range(p+1))
    assert all(len(x & y) == 3 for x, y in zip(path, path[1:]))
    a, b = [frozenset(t) for t in data["marks"]]
    assert a != b and all(len(t) == 3 and p in t and t-{p} <= set(F) for t in (a, b))
    assert a <= path[0] and b <= path[-1]
    old = [frozenset((*t, p)) for t in sphere if t != F]
    assert sum(map(check.volume6, old)) == sum(map(check.volume6, path))
    incidences = defaultdict(list)
    for t in path:
        for f in combinations(sorted(t), 3):
            z, = t-set(f)
            incidences[f].append(sign(dot(check.normal(f), points[z])))
    final = {tuple(f) for f in data.get("final", data["sphere"])}
    assert len(final) == len(sphere) and F in final
    if final != sphere:
        check.shell(F, final, flat)
    expected = final-{F} | {tuple(sorted((*e, p))) for e in combinations(F, 2)}
    assert {t for t, z in incidences.items() if len(z) == 1} == expected
    assert all(len(z) == 1 or sorted(z) == [-1, 1] for z in incidences.values())
    if full:
        masks = {t: sum(1 << i for i in t) for t in path}
        out = check.exclusions(path)

        def separated(A, B):
            # A supporting plane of A through all common vertices suffices
            # when every vertex exclusive to B lies strictly outside it.
            # Perturb by a function zero on the common face, positive on
            # the other vertices of A, leaving the strict signs on B intact.
            diff = masks[B] & ~masks[A]
            return any(not tip & masks[B] and not diff & ~open_half_space
                       for tip, open_half_space in out[A])

        for x, y in combinations(path, 2):
            assert (separated(x, y) or separated(y, x)
                    or check.separates(x, y)), (x, y)
    return len(set(old)-set(path))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=argparse.FileType("r"))
    parser.add_argument("--full", action="store_true", help="check every cell pair")
    args = parser.parse_args()
    cert = json.load(args.file)
    loss = audit(cert, args.full)
    print(f'{len(cert["points"])} vertices, {len(cert["path"])} cells, '
          f'{loss} original cells absent, audit passed.')
