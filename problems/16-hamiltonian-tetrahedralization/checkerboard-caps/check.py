"""Exact coordinate, adjacency, flip and path checks for checkerboard-caps.tex."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import lcm
import random

if not __debug__:
    raise RuntimeError("The checks require assertions.")


def cell(*labels):
    t = tuple(sorted(labels))
    assert len(set(t)) == len(t)
    return t


def faces(t):
    return tuple(combinations(t, 3))


def bracket(a, b, c, d):
    x, y, z = (i - j for i, j in zip(b, a))
    u, v, w = (i - j for i, j in zip(c, a))
    p, q, r = (i - j for i, j in zip(d, a))
    return x * (v * r - w * q) + y * (w * p - u * r) + z * (u * q - v * p)


def side(points, f, i):
    return bracket(*(points[j] for j in (*f, i)))


def coordinates(k, kind):
    """Produce rational inputs and return uniformly scaled integer triples."""
    n = 3 * k
    m = n - 1
    t = 1 + F(1, n)
    u = F(4, m - 3)
    depth = 2 if kind == "general" else t * (3 - t)
    rho = F(1, 100 * m**4)
    eps = rho / 16
    delta = F(1, 64)
    pts = [(i, i**2, 0) for i in range(n)]
    p = tuple(rho * sum(c) / n for c in zip(*pts))
    a = (*p[:2], 1)
    b = (*p[:2], -1)
    pts.extend((a, b))
    for j in range(k):
        i = 3 * j
        z = i + t
        r = (z, z**2 - depth, 0) if j < k - 1 else (m + u, m * (m + u) + 1, 0)
        x = tuple((1 - eps) * h + eps * v for h, v in zip(a, r))
        y = tuple(F(v + w, 2) + delta * (s - h)
                  for v, w, s, h in zip(pts[i + 1], pts[i + 2], x, a))
        pts.extend((x, y))
    scale = lcm(*(i.denominator for p in pts for i in p))
    assert all((scale * i).denominator == 1 for p in pts for i in p)
    integer = [tuple(int(scale * i) for i in p) for p in pts]
    if kind == "general":
        gen = random.Random(4096 + k)
        integer = [tuple(10**24 * i + gen.randrange(-999999, 1000000) for i in p)
                   for p in integer]
    return integer


def hull(pts, ids):
    """Return the actual supporting flats, identified by their vertex sets."""
    result = set()
    for f in combinations(sorted(ids), 3):
        coplanar = set(f)
        direction = 0
        for i in ids:
            if i in f:
                continue
            z = side(pts, f, i)
            if not z:
                coplanar.add(i)
            elif z * direction < 0:
                break
            else:
                direction = z
        else:
            assert direction
            result.add(tuple(sorted(coplanar)))
    return result


def incidences(mesh):
    at = defaultdict(list)
    for t in mesh:
        for f in faces(t):
            at[f].append(t)
    assert all(1 <= len(o) <= 2 for o in at.values())
    return at


def touching(a, b):
    return len(set(a) & set(b)) == 3


class Example:
    def __init__(self, k, kind):
        self.k = k
        self.kind = kind
        self.n = n = 3 * k
        self.pts = coordinates(k, kind)
        self.a, self.b = n, n + 1
        self.caps = tuple(self.make_cap(j) for j in range(k))
        self.outer = frozenset(t for pack in self.caps for t in pack)
        self.fan = frozenset(self.row(i, upper) for i in range(1, n - 1)
                             for upper in (True, False))
        self.axis = frozenset(self.axial(i) for i in range(n))
        self.start = self.fan | self.outer
        self.boundary = frozenset(f for f, v in incidences(self.start).items() if len(v) == 1)
        self.cache = set()
        self.orders = 0

    def xy(self, j):
        return self.n + 2 + 2 * j, self.n + 3 + 2 * j

    def row(self, i, upper):
        return cell(self.a if upper else self.b, 0, i, i + 1)

    def axial(self, i):
        return cell(self.a, self.b, i, (i + 1) % self.n)

    def make_cap(self, j):
        a, b = self.a, self.b
        u, v, w, z = (i % self.n for i in range(3 * j, 3 * j + 4))
        x, y = self.xy(j)
        return (cell(x, a, u, v), cell(x, a, v, w), cell(x, a, w, z),
                cell(x, y, v, w), cell(y, b, v, w))

    def test_facets(self):
        k, n = self.k, self.n
        a, b = self.a, self.b
        ids = range(5 * k + 2)
        assert len(self.pts) == len(ids)
        if self.kind == "general":
            assert all(bracket(*t) for t in combinations(self.pts, 4))
        host = {cell(p, i, (i + 1) % n) for p in (a, b) for i in range(n)}
        assert host == hull(self.pts, range(n + 2))
        base = set(host)
        for j in range(k):
            x, y = self.xy(j)
            i = 3 * j
            visible = set()
            for f in sorted(host):
                signs = {side(self.pts, f, z) > 0 for z in range(n + 2) if z not in f}
                assert len(signs) == 1 and side(self.pts, f, x)
                if (side(self.pts, f, x) > 0) not in signs:
                    visible.add(f)
            assert visible == {cell(a, r, (r + 1) % n) for r in range(i, i + 3)}
            base -= visible
            base.update(cell(x, r, (r + 1) % n) for r in range(i, i + 3))
            base.update((cell(a, x, i), cell(a, x, (i + 3) % n)))
        middle = [*range(n + 2), *(self.xy(j)[0] for j in range(k))]
        sides = set(base)
        for j in range(k):
            x, y = self.xy(j)
            i = 3 * j
            visible = set()
            for f in base:
                signs = {side(self.pts, f, z) > 0 for z in middle if side(self.pts, f, z)}
                assert len(signs) == 1 and side(self.pts, f, y)
                if (side(self.pts, f, y) > 0) not in signs:
                    visible.add(f)
            assert visible == {cell(p, i + 1, i + 2) for p in (x, b)}
            sides -= visible
            sides.update(cell(y, p, r) for p in (x, b) for r in (i + 1, i + 2))
        assert sides == self.boundary and len(sides) == 10 * k
        if self.kind == "flat":
            for j in range(1, k - 1):
                left = self.xy(j - 1)[0]
                right = self.xy(j)[0]
                for sf in (sides, base):
                    sf.remove(cell(a, 3 * j, left))
                    sf.remove(cell(a, 3 * j, right))
                    sf.add(cell(a, 3 * j, left, right))
                assert self.crosses_line(a, 3 * j, left, right)
        assert base == hull(self.pts, middle)
        assert sides == hull(self.pts, ids)

    def crosses_line(self, i, j, l, r):
        p = self.pts
        q = next(s for s in range(len(p)) if side(p, (i, j, l), s))
        return (side(p, (i, j, q), l) * side(p, (i, j, q), r) < 0 and
                side(p, (l, r, q), i) * side(p, (l, r, q), j) < 0)

    @lru_cache(None)
    def volume(self, t):
        value = abs(bracket(*(self.pts[i] for i in t)))
        assert value > 0
        return value

    @lru_cache(None)
    def verify_face(self, f, owners):
        def opposite(t):
            i, = set(t) - set(f)
            return i
        signs = [side(self.pts, f, opposite(t)) for t in owners]
        if len(signs) == 1:
            assert f in self.boundary
            assert all(side(self.pts, f, z) * signs[0] >= 0 for z in range(len(self.pts)))
        else:
            assert signs[0] * signs[1] < 0

    def check_mesh(self, mesh):
        if mesh in self.cache:
            return
        at = incidences(mesh)
        assert self.boundary == {f for f, v in at.items() if len(v) == 1}
        for f, v in at.items():
            self.verify_face(f, tuple(sorted(v)))
        assert set().union(*mesh) == set(range(len(self.pts)))
        assert sum(map(self.volume, mesh)) == sum(map(self.volume, self.start))
        self.cache.add(mesh)

    def flip(self, s, t, after):
        p = self.pts
        u, = set(s) - set(t)
        v, = set(t) - set(s)
        f = tuple(sorted(set(s) & set(t)))
        assert side(p, f, u) * side(p, f, v) < 0
        values = [side(p, (u, v, f[i]), f[(i + 1) % 3]) for i in range(3)]
        assert min(values) > 0 or max(values) < 0
        assert set(after) == {cell(u, v, *e) for e in combinations(f, 2)}
        assert sum(map(self.volume, after)) == self.volume(s) + self.volume(t)

    def verify_cover(self, mesh, paths):
        self.check_mesh(mesh)
        assert set().union(*(set(seq) for seq in paths)) == mesh
        assert sum(map(len, paths)) == len(mesh)
        for path in paths:
            assert path and all(touching(s, t) for s, t in zip(path, path[1:]))
        self.orders += 1

    def ladder(self, moves):
        """0 leaves a split. 1 flips at x12. 2 flips at A01."""
        a, k = self.a, self.k
        h = lambda i: self.row(i, True)
        d = lambda i: self.row(i, False)
        paths = []
        left, c, right, u, v = self.caps[0]
        path = [left, h(1), d(1), v, u, c, right, h(2), d(2)]
        mesh = set(self.start)
        for j, move in enumerate(moves, 1):
            r, s, t = range(3 * j, 3 * j + 3)
            x, y = self.xy(j)
            left, c, right, u, v = self.caps[j]
            if move == 0:
                path += [d(r), h(r), left]
                paths.append(path)
                path = [h(s), h(t), right, c, u, v, d(s), d(t)]
            elif move == 1:
                first, second, third = cell(x, y, a, s), cell(x, y, a, t), cell(y, a, s, t)
                new = (first, second, third)
                self.flip(c, u, new)
                mesh.difference_update((c, u))
                mesh.update(new)
                path += [d(r), h(r), left, first, second, right, h(t), h(s), third, v, d(s), d(t)]
            else:
                assert move == 2
                n0, n1, edge = cell(a, 0, x, r), cell(a, 0, x, s), cell(0, x, r, s)
                new = (n0, n1, edge)
                self.flip(left, h(r), new)
                mesh.difference_update((left, h(r)))
                mesh.update(new)
                path += [d(r), edge, n0, n1, h(s), d(s), v, u, c, right, h(t), d(t)]
        i = self.n - 3
        left, c, right, u, v = self.caps[-1]
        path += [d(i), h(i), left, c, u, v, d(i + 1), h(i + 1), right]
        paths.append(path)
        assert len(paths) == 1 + moves.count(0)
        assert len(self.outer - mesh) == 2 * moves.count(1) + moves.count(2)
        assert len(self.fan - mesh) == moves.count(2)
        self.verify_cover(frozenset(mesh), paths)

    def axial_cover(self, count):
        k, a, b = self.k, self.a, self.b
        h = self.axial
        mesh = set(self.axis | self.outer)
        count = min(count, (k + 1) // 2)
        chunks = [2] * (count - 1) + [k - 2 * (count - 1)]
        paths, j = [], 0
        for length in chunks:
            path = []
            for i in range(length):
                left, c, right, u, v = self.caps[j]
                r, s, t = range(3 * j, 3 * j + 3)
                if i == 0:
                    path += [left, h(r), h(s), v, u, c, right, h(t)]
                elif i == length - 1:
                    path += [h(r), left, c, u, v, h(s), h(t), right]
                else:
                    x, _ = self.xy(j)
                    n0, n1, edge = cell(a, b, x, r), cell(a, b, x, s), cell(b, x, r, s)
                    new = (n0, n1, edge)
                    self.flip(left, h(r), new)
                    mesh.difference_update((left, h(r)))
                    mesh.update(new)
                    path += [n0, edge, n1, h(s), v, u, c, right, h(t)]
                j += 1
            paths.append(path)
        assert j == k and len(paths) == count
        assert len(self.outer - mesh) == max(0, k - 2 * count)
        self.verify_cover(frozenset(mesh), paths)

    def run(self):
        self.test_facets()
        self.check_mesh(self.start)
        for moves in product(range(3), repeat=self.k - 2):
            self.ladder(moves)
        for q in range(1, self.k):
            self.axial_cover(q)
        print(f"{self.kind:7} k={self.k}, vertices={len(self.pts)}, "
              f"quadrilaterals={0 if self.kind == 'general' else self.k - 2}, "
              f"meshes={len(self.cache)}, covers={self.orders}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="*", default=[3, 4, 6, 8])
    args = parser.parse_args()
    for number in args.k:
        if number < 3:
            parser.error("k must be at least three")
        for mode in ("general", "flat"):
            Example(number, mode).run()
