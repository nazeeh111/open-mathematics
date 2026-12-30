"""Rational examples in actual convex hulls. Requires scan.py."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm
import random

from scan import chambers, cuts, pareto, pattern, powerset

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def simplex(*vertices):
    assert len(set(vertices)) == len(vertices)
    return tuple(sorted(vertices))


def sides(t):
    return combinations(t, 3)


def bracket(a, b, c, d):
    x, y, z = (i - h for i, h in zip(b, a))
    s, t, u = (i - h for i, h in zip(c, a))
    v, w, r = (i - h for i, h in zip(d, a))
    return x * (t * r - u * w) + y * (u * v - s * r) + z * (s * w - t * v)


def integral(pts, flat):
    scale = lcm(*(x.denominator for p in pts for x in p))
    assert all((scale * x).denominator == 1 for p in pts for x in p)
    data = [tuple(int(scale * x) for x in p) for p in pts]
    if flat:
        return data
    rng = random.Random(1769 + len(pts))
    return [tuple(10**18 * x + rng.randrange(-10**7, 10**7) for x in p) for p in data]


def check_cover(mesh, links):
    """The links must be a forest of disjoint paths on all the actual cells."""
    deg = Counter()
    label = {c: i for i, c in enumerate(mesh)}
    for a, b in links:
        assert len(set(a) & set(b)) == 3
        assert label[a] != label[b]
        x, y = label[a], label[b]
        for c in mesh:
            if label[c] == y:
                label[c] = x
        deg[a] += 1
        deg[b] += 1
    assert all(deg[c] <= 2 for c in mesh)
    assert len(set(label.values())) == len(mesh) - len(links)
    return len(mesh) - len(links)


class Data:
    def __init__(self, m, marked, flat):
        self.m, self.marked, self.flat = m, marked, flat
        a, b, z = self.a, self.b, self.z = m + 1, m + 2, m + 3
        height = (m + 1)**2
        eps = F(1, 128 * height)
        pts = [(i, height - i*i, 0) for i in range(m + 1)]
        pts.extend([(0, 0, 1), (0, 0, -1)])
        pts.append((-eps * m, -eps * (2 * height - m*m), 0))
        self.fan = {simplex(a, b, i - 1, i) for i in range(1, m + 1)}
        self.first = simplex(a, b, z, 0)
        self.last = simplex(a, b, z, m)
        self.outside = {self.first, self.last}
        self.pairs = {}
        self.apex = {}
        for i in sorted(marked):
            t = i - F(1, 2)
            d = F(1, 4) if flat else 0
            v = self.apex[i] = len(pts)
            pts.append(((1 - eps) * t, (1 - eps) * (height - t*t + d), eps))
            self.pairs[i] = tuple(simplex(h, v, i - 1, i) for h in (a, b))
            self.outside.update(self.pairs[i])
        self.pts = integral(pts, flat)
        if not flat:
            assert all(bracket(*c) for c in combinations(self.pts, 4))
        self.cache = {}
        self.separations = set()
        self.boundary = self.surface(self.outside | self.fan)
        self.test_boundary()
        self.volume = sum(map(self.size, self.outside | self.fan))

    def det(self, f, i):
        key = f, i
        if key not in self.cache:
            self.cache[key] = bracket(*(self.pts[j] for j in (*f, i)))
        return self.cache[key]

    def size(self, c):
        vol = abs(self.det(c[:3], c[3]))
        assert vol
        return vol

    def surface(self, mesh):
        sides_of = defaultdict(list)
        for c in mesh:
            self.size(c)
            for f in sides(c):
                u, = set(c) - set(f)
                sides_of[f].append(self.det(f, u))
        for signs in sides_of.values():
            if len(signs) > 1:
                assert len(signs) == 2 and signs[0] * signs[1] < 0
        return {f for f, signs in sides_of.items() if len(signs) == 1}

    def verify_pair(self, c, d):
        """Add weak separating planes to obtain a strict one off the common face."""
        if (c, d) in self.separations:
            return
        s, t = set(c), set(d)
        need = s ^ t
        for f in combinations(sorted(s | t), 3):
            values = {i: self.det(f, i) for i in s | t}
            if ((max(values[i] for i in s) <= 0 <= min(values[i] for i in t)) or
                    (min(values[i] for i in s) >= 0 >= max(values[i] for i in t))):
                need.difference_update(i for i, v in values.items() if v)
                if not need:
                    self.separations.add((c, d))
                    return
        raise ValueError(("No separating plane", c, d))

    def test_boundary(self):
        ids = range(len(self.pts))
        hull = set()
        for f in combinations(ids, 3):
            orientation, rem = 0, []
            for i in ids:
                s = self.det(f, i)
                if s * orientation < 0:
                    break
                if not s:
                    rem.append(i)
                else:
                    orientation = s
            else:
                assert orientation
                hull.add(tuple(rem))
        expected = set(self.boundary)
        count = 0
        if self.flat:
            for i in self.marked:
                if i + 1 in self.marked:
                    x, y = self.apex[i], self.apex[i + 1]
                    expected.remove(simplex(self.a, x, i))
                    expected.remove(simplex(self.a, y, i))
                    expected.add(simplex(self.a, i, x, y))
                    assert self.det((self.a, i, x), y) == 0
                    assert self.det((self.a, i, self.b), x) * self.det((self.a, i, self.b), y) < 0
                    assert self.det((x, y, self.b), i) * self.det((x, y, self.b), self.a) < 0
                    count += 1
        assert hull == expected
        self.quads = count
        assert set().union(*hull) == set(ids)
        self.verified = 0

    def test_flip(self, i, j, k):
        a, b = self.a, self.b
        f = a, b, j
        assert self.det(f, i) * self.det(f, k) < 0
        signs = [self.det((i, k, f[t]), f[(t + 1) % 3]) for t in range(3)]
        assert min(signs) > 0 or max(signs) < 0

    def witness(self, removed):
        """Build a chamber traversal from its axial cell and open the required links."""
        a, b, m = self.a, self.b, self.m
        mesh = set(self.outside | self.fan)
        links, pivots = [(self.first, self.last)], []
        for first, last in chambers(m, removed):
            for j in range(first + 1, last):
                self.test_flip(first, j, j + 1)
                mesh.remove(simplex(a, b, first, j))
                mesh.remove(simplex(a, b, j, j + 1))
                mesh.add(simplex(a, b, first, j + 1))
                mesh.update(simplex(h, first, j, j + 1) for h in (a, b))
            pivot = simplex(a, b, first, last)
            pivots.append(pivot)
            path = [pivot]
            if last == first + 1:
                path.extend(self.pairs.get(last, ()))
            else:
                upper = True
                for j in range(last, first + 1, -1):
                    x, y = (a, b) if upper else (b, a)
                    path.append(simplex(x, first, j - 1, j))
                    bridge = self.pairs.get(j, ())
                    extra = self.pairs.get(first + 1, ()) if j == first + 2 else ()
                    if not bridge:
                        bridge, extra = extra, ()
                    path.extend(bridge if upper else reversed(bridge))
                    path.append(simplex(y, first, j - 1, j))
                    path.extend(reversed(extra) if upper else extra)
                    upper = not upper
            links.extend(zip(path, path[1:]))
        missing = cuts(m, removed, self.marked)
        chain = [self.first, *pivots, self.last]
        links += [e for j, e in enumerate(zip(chain, chain[1:])) if j not in missing]
        paths = check_cover(mesh, links)
        assert paths == len(missing)
        assert self.surface(mesh) == self.boundary
        assert sum(map(self.size, mesh)) == self.volume
        for c, d in combinations(sorted(mesh), 2):
            self.verify_pair(c, d)
        assert len(mesh) - len(self.outside) == m + len(removed)
        assert len(self.fan - mesh) == len(removed | {i + 1 for i in removed})
        self.verified += 1


def run():
    totals = [0, 0, 0]
    for flat in (True, False):
        for m in range(1, 6):
            tested = 0
            for marks in powerset(m):
                data = Data(m, marks, flat)
                for z in powerset(m - 1):
                    data.witness(z)
                tested += data.verified
                totals[0] += 1
                totals[1] += data.verified
                totals[2] += len(data.separations)
            print("small", "flat" if flat else "general", "m", m, "meshes", tested)
        for k in (1, 2):
            m = 15 * k - 3
            data = Data(m, pattern(k), flat)
            for t in range(k + 1):
                data.witness(pareto(k, t))
            assert data.quads == (k if flat else 0)
            totals[0] += 1
            totals[1] += data.verified
            totals[2] += len(data.separations)
            print("family k", k, "quadrilaterals", data.quads,
                  "sites", len(data.pts), "meshes", data.verified)
    print("Instances, meshes and cell-pair checks", *totals)


if __name__ == "__main__":
    run()
