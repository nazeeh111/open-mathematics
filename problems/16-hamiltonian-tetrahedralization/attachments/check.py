"""Exact replay independent of make.py, using only Python's standard library."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("enable Python assertions")


def wedge(a, b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i, j in combinations(range(4), 2))


class Geometry:
    def __init__(self, points):
        self.points = points
        assert all(len(v) == 4 and all(type(t) is int for t in v) and v[3] > 0
                   for v in points.values())
        self.ext = {(a, b): wedge(x, y) for a, x in points.items()
                    for b, y in points.items()}

    def det(self, a, b, c, d):
        e, f, g, h, i, j = self.ext[a, b]
        r, s, t, u, v, w = self.ext[c, d]
        return e*w - f*v + g*u + h*t - i*s + j*r

    def vol(self, t):
        return Fraction(abs(self.det(*t)), prod(self.points[z][-1] for z in t))

    def support(self, face):
        d = {i: self.det(*face, i) for i in self.points}
        assert min(d.values()) < max(d.values())
        if min(d.values()) < 0 < max(d.values()):
            return None
        return frozenset(i for i in d if not d[i])

    @lru_cache(maxsize=50000)
    def circuit(self, s):
        # A minimal affine dependence has four points on a plane,
        # or five points with no coplanar four. Vertices are extreme.
        pad = ()
        if len(s) == 4:
            if self.det(*s):
                return None
            pad = (next(z for z in self.points if self.det(*s[:3], z)),)
        w = [(-1)**i*self.det(*(s[:i]+s[i+1:]+pad)) for i in range(len(s))]
        if 0 in w:
            return None
        assert all(sum(c*self.points[z][j] for c, z in zip(w, s)) == 0 for j in range(4))
        r = frozenset(z for z, c in zip(s, w) if c > 0)
        assert 2 <= len(r) <= len(s)-2
        return r, frozenset(s)-r

    def compatible(self, a, b):
        """Test convex intersection equals the face on the common labels."""
        for u, v in [(a, b), (b, a)]:
            extra = v-u
            for x in u-v:
                f = u - {x}
                q = self.det(*f, x)
                if all(q*self.det(*f, y) < 0 for y in extra):
                    return True
        # General Radon test, including internal flat quadrilaterals.
        union = sorted(a | b)
        for k in (4, 5):
            for s in combinations(union, k):
                parts = self.circuit(s)
                if parts:
                    e, f = parts
                    if (e <= a and f <= b) or (e <= b and f <= a):
                        return False
        return True

    def mesh(self, order, mode, size):
        cells = [frozenset(t) for t in order]
        assert all(len(v) == 4 for v in order)
        assert len(set(cells)) == len(cells)
        assert set().union(*cells) == set(self.points)
        sides = defaultdict(list)
        for t in cells:
            assert len(t) == 4 and self.det(*t)
            for x in t:
                f = t - {x}
                sides[f].append(self.det(*sorted(f), x))
        assert all(len(s) == 1 or (len(s) == 2 and s[0]*s[1] < 0) for s in sides.values())
        bd = [f for f, v in sides.items() if len(v) == 1]
        assert len(bd) == 2*len(self.points)-4
        supports = Counter(self.support(f) for f in bd)
        assert None not in supports
        assert all(supports[f] == len(f)-2 for f in supports)
        base, = (f for f in supports if len(f) > 3)
        assert len(base) == size
        for x in self.points:
            assert set.intersection(*(set(f) for f in supports if x in f)) == {x}
        # This many true supporting faces, after triangulation, already
        # accounts for every face of a convex polytope on these vertices.
        for a, b in combinations(cells, 2):
            assert self.compatible(a, b), (a, b)
        assert sum(self.vol(c) for c in cells) == sum(self.vol([*f, "p"]) for f in bd)
        if mode != "old":
            assert all(len(a & b) == 3 for a, b in zip(cells, cells[1:]))
            if mode == "cycle":
                assert len(cells[0] & cells[-1]) == 3
        return set(cells), set(supports), base


def all_paths(cells, side1, side2):
    a, = [t for t in cells if side1 <= t]
    b, = [t for t in cells if side2 <= t]

    def count(v, unseen):
        if v == b:
            return int(not unseen)
        return sum(count(w, unseen-{w}) for w in unseen if len(w & v) == 3)

    return count(a, cells-{a})


def longest(core, ears):
    """Weighted diameter from a single bottom-up pass on the augmented tree."""
    nodes = core | ears
    graph = {v: {w for w in nodes if len(w & v) == 3 and w != v} for v in nodes}
    assert {u for u in nodes if len(graph[u]) == 1} == ears
    assert sum(map(len, graph.values())) == 2*(len(nodes)-1)
    seen = set()

    def visit(node, prev):
        assert node not in seen
        seen.add(node)
        branches = [visit(w, node) for w in graph[node] if w != prev]
        weight = 2 if node in ears else int(len(graph[node]) < 3)
        best = sorted([a for a, _ in branches]+[0, 0], reverse=True)
        return weight+best[0], max([weight+sum(best[:2])]+[b for _, b in branches])

    _, value = visit(min(core, key=sorted), None)
    assert seen == nodes
    return value


def inspect(data):
    word = data["word"]
    k = len(word)
    assert k >= 3 and set(word) <= {3, 4}
    g = Geometry(data["vertices"])
    assert len(g.points) == 10*k+1 and g.points["p"] == [0, 0, 1, 1]
    old, hull, C = g.mesh(data["old"], "old", 3*k)
    assert len(old) == 13*k-2 and all("p" in t for t in old)
    assert {f - {"p"} for f in old if not f - {"p"} <= C} == {
        f for f in hull if f != C and "p" not in f}
    flat = {t for t in old if t - {"p"} <= C}
    ears = set()
    claimed = set()
    for i, height in enumerate(word):
        d, x, c, a, b, r, s, t, u, v = [z+str(i) for z in "dxcab12345"]
        l = 6*i
        rows = [(8,-8,0),(0,0,0),(-8,-8,0),(4,height,1),(-4,height,1),
                (6,0,4),(3,7,4),(0,10,4),(-3,7,4),(-6,0,4)]
        for y, original in zip((d,x,c,a,b,r,s,t,u,v), rows):
            A, B, h, j = g.points[y]
            assert (A-8*l, B+2*l*A-8*l*l, h) == original and j == h+1
        assert (g.det("p", b, x, d) == 0) == (height == 4)
        assert (g.det("p", a, x, c) == 0) == (height == 4)
        assert {d,x,c} <= C
        ears.add(frozenset(["p",d,x,c]))
        group = [frozenset(["p", *s]) for s in (
            (c,x,b),(x,a,b),(a,x,d),(a,d,r),(a,r,s),(a,s,t),
            (t,a,b),(t,b,u),(u,b,v),(v,b,c))]
        assert set(group) <= old and not set(group) & claimed
        assert all(len(y & z) == 3 for y, z in zip(group, group[1:]+group[:1]))
        assert all_paths(set(group), {"p",x,c}, {"p",d,x}) == 0
        claimed.update(group)
    assert ears <= flat and old-claimed == flat
    diameter = longest(flat-ears, ears)
    if data["layout"] == "chain":
        assert diameter == k+4
    answer = {}
    for mode in (["path", "cycle"] if set(word) == {3} else ["cycle"]):
        cells, walls, _ = g.mesh(data[mode], mode, 3*k)
        assert walls == hull
        losses = len(old - cells)
        if set(word) == {3}:
            assert data["weight"] == diameter
            assert losses == 4*k-2-(diameter if mode == "path" else 0)
        answer[mode] = (len(cells), losses)
    g.circuit.cache_clear()
    return len(g.points), len(old), diameter, answer


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    files = sorted(base.glob("*.json"))
    assert {f.stem for f in files} == {
        "chain-333","balanced-33333","balanced-33333333","chain-33333333333",
        "balanced-444444","chain-4434344"}
    for f in files:
        data = json.loads(f.read_text())
        assert data["layout"]+"-"+"".join(map(str, data["word"])) == f.stem
        print(f.stem, *inspect(data), flush=True)
