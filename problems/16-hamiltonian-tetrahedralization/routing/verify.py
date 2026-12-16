"""Exact checks for marked fans. Python 3.10+, standard library, no solver.

Run with assertions enabled. All predicates use integer determinants after
clearing a single denominator for the entire point set. The local enumerator
starts from the oriented shell, independently of the constructions in the paper.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm


def key(labels):
    return tuple(sorted(labels))


def triples(labels):
    return combinations(labels, 3)


def sign(a):
    return (a > 0) - (a < 0)


def det(p, q, r, s):
    a, b, c = ([y - x for x, y in zip(p, t)] for t in (q, r, s))
    return sum(a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3]
                       - b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3))


def lift(data, pole, offset):
    pts = {pole: (0, 0, 0)}
    for v, (x, y, h) in data.items():
        assert offset + h > 0
        pts[v] = tuple(Q(k, offset + h) for k in (x, y, 1))
    scale = lcm(*(z.denominator for p in pts.values() for z in p))
    return {v: tuple(int(z * scale) for z in p) for v, p in pts.items()}


class Geometry:
    def __init__(self, pts):
        self.pts = pts
        self.V = key(pts)
        self.vol = {t: det(*(pts[i] for i in t)) for t in combinations(self.V, 4)}
        self.cells = {t for t in self.vol if self.vol[t]}

    def side(self, f, v):
        if v in f:
            return 0
        assert f == key(f)
        return self.vol[key((*f, v))] * (-1)**sum(x > v for x in f)

    def facets(self):
        hull = set()
        for f in triples(self.V):
            directions = {v: sign(self.side(f, v)) for v in self.V}
            if len(set(directions.values())) == 2:
                hull.add(key(v for v, d in directions.items() if not d))
        return hull

    def faces(self, t):
        assert t in self.cells
        return {t[:i] + t[i+1:]: sign(self.vol[t]) * (-1)**(3-i)
                for i in range(4)}

    def boundary(self, mesh):
        assert len(mesh) == len(set(mesh))
        incidence = defaultdict(list)
        for t in mesh:
            for f, s in self.faces(t).items():
                incidence[f].append(s)
        assert all(len(S) == 1 or sorted(S) == [-1, 1] for S in incidence.values())
        return {f: S[0] for f, S in incidence.items() if len(S) == 1}

    def volume(self, mesh):
        return sum(abs(self.vol[t]) for t in mesh)

    def circuits(self):
        # In convex position there are no collinear triples. A minimal
        # dependence is on four coplanar or five affinely spanning vertices.
        for v in combinations(self.V, 4):
            if self.vol[v]:
                continue
            def area(t, i, j):
                a, b, c = (self.pts[u] for u in t)
                return (b[i]-a[i])*(c[j]-a[j]) - (b[j]-a[j])*(c[i]-a[i])
            for i, j in combinations(range(3), 2):
                d = [(-1)**k * area(v[:k]+v[k+1:], i, j) for k in range(4)]
                if any(d):
                    assert all(d)
                    yield v, d
                    break
            else:
                raise AssertionError("a collinear triple was not expected")
        for v in combinations(self.V, 5):
            d = [(-1)**k * self.vol[v[:k]+v[k+1:]] for k in range(5)]
            if all(d):
                yield v, d

    def compatibility(self):
        if hasattr(self, "allowed"):
            return self.allowed
        self.allowed = {t: self.cells - {t} for t in self.cells}
        for v, d in self.circuits():
            L = {i for i, a in zip(v, d) if a < 0}
            R = set(v) - L
            assert min(len(L), len(R)) >= 2
            left = [t for t in self.cells if L <= set(t)]
            right = [t for t in self.cells if R <= set(t)]
            for t in left:
                self.allowed[t].difference_update(right)
            for t in right:
                self.allowed[t].difference_update(left)
        return self.allowed

    def check(self, old, new):
        assert self.boundary(new) == self.boundary(old)
        assert self.volume(new) == self.volume(old)
        allowed = self.compatibility()
        assert all(b in allowed[a] for a, b in combinations(new, 2))

    def fillings(self, old, fixed):
        """Extend the exposed faces one owner at a time, in either orientation.

        A valid filling has exactly one still unchosen tetrahedron incident
        with each demand. Hence choosing the least populated demand is exhaustive.
        """
        initial = self.boundary(old)
        allowed = self.compatibility()
        candidates = set.intersection(self.cells.copy(), *(allowed[t] for t in fixed))
        faces = {t: self.faces(t) for t in candidates}
        index = defaultdict(set)
        for t, fs in faces.items():
            for f, s in fs.items():
                index[f, s].add(t)

        def grow(chosen, remaining, demand, volume):
            if not demand:
                if volume == 0:
                    self.check(old, chosen)
                    yield chosen
                return
            options = min((index[h] & remaining for h in sorted(demand.items())),
                          key=len)
            for t in sorted(options):
                if abs(self.vol[t]) > volume:
                    continue
                more = demand.copy()
                for f, s in faces[t].items():
                    if f in more:
                        if more.pop(f) != s:
                            break
                    else:
                        if f in initial:
                            break
                        more[f] = -s
                else:
                    yield from grow(chosen + (t,), remaining & allowed[t], more,
                                    volume - abs(self.vol[t]))
        return grow((), candidates, initial, self.volume(old))


def dual(mesh):
    return [{j for j, b in enumerate(mesh) if len(set(a) & set(b)) == 3}
            for a in mesh]


def traversal(mesh, first=None, last=None):
    graph = dual(mesh)
    def owners(f):
        if f is None:
            return set(range(len(mesh)))
        ids = {i for i, t in enumerate(mesh) if set(f) <= set(t)}
        assert len(ids) == 1
        return ids
    finish = owners(last)

    @lru_cache(None)
    def search(i, pending):
        if not pending:
            return i in finish
        if last is not None and i in finish:
            return False
        return any(search(j, pending - {j}) for j in graph[i] & pending)

    return any(search(i, frozenset(range(len(mesh))) - {i}) for i in owners(first))


def ordered(mesh, cycle=False):
    target = list(mesh[1:]) + ([mesh[0]] if cycle else [])
    assert len(set(mesh)) == len(mesh)
    assert all(len(set(a) & set(b)) == 3 for a, b in zip(mesh, target))


def cut_example():
    pts = lift({"A": (0, 0, 0), "B": (10, 0, 0), "C": (10, 10, 0),
                "D": (0, 10, 0), "v": (7, 3, -1), "w": (5, 7, -1),
                "x": (3, 5, -1), "L": (0, -5, 5), "H": (15, 10, 5)}, "u", 2)
    g = Geometry(pts)
    base = "ABv BCv CDw DAx Cvw Dwx Axv vwx ABL BCH".split()
    assert g.facets() == {key(f) for f in base + "uDAL uDCH uLB uBH".split()}
    cone = [key("u" + f) for f in base]
    assert not traversal(cone)
    root = [key(t) for t in "uABv uBCv uCvw uCDw uDwx uDAx uAwx Awxv uAwv".split()]
    g.check(cone[:-2], root)
    ordered(root, True)
    answer = [key(t) for t in "vLuA vLAB vLuB vHuB vHBC vHuC".split()] + root[2:]
    g.check(cone, answer)
    ordered(answer, True)
    print("two cuts: 10 vertices, 2 quadrilateral facets, "
          "no path in the chosen cone, verified 13-cell cycle")


def example(m):
    assert m >= 2
    z = [str(i) for i in range(1, m+2)]
    t, d = z[0], z[-1]
    data = {"A": (-2, 0, 0), "r": (6, -2, 0), "s": (2, 0, 4), "B": (3, 2, 21)}
    for i, q in enumerate(z, 1):
        x = (4*i-2) if i > 1 else 0
        data[q] = (x, x, 10*x-Q(x, 10*(x+1)))
    g = Geometry(lift(data, "p", 1))
    base = [("A", "r", t), ("r", "s", t), ("s", "B", t)]
    rail = lambda a: [(a, i, j) for i, j in zip(z, z[1:])]
    base += rail("B") + list(reversed(rail("A")))
    other = [("r", "s", "B"), ("r", "B", d)]
    incident = [("p", "A", "r"), ("p", "r", d), ("p", "A", d)]
    assert g.facets() == {key(f) for f in base + other + incident}
    cone = lambda faces: tuple(key((*f, "p")) for f in faces)
    local, external = map(cone, (base, other))
    ordered(local, True)
    full = local[2:] + local[:2] + external
    ordered(full)
    return g, local, external, d


def predicted(m):
    """The series coefficients via compositions, with even[0] the empty word."""
    def catalan(i):
        return comb(2*i, i) // (i+1)

    even, odd = [1], [0]
    for j in range(1, m+1):
        def part(g):
            return 1 if g == 1 else 2**(g-2)
        even.append(sum(part(g) * odd[j-g] for g in range(1, j+1)))
        odd.append(sum(part(g) * even[j-g] for g in range(1, j+1)))
    a, b = even[m], odd[m]
    c = sum(even[:-1]) + sum(odd[:-1])
    h = 2**(m-1)
    return 2*catalan(m+1) - catalan(m), [
        h, 1, a+c, b+c, h+1, 0, 0, b+2*c, a+2*c, 1
    ]


def obstruction(m):
    g, local, external, d = example(m)
    ports = [("p", i, j) for i, j in zip(("A","r","s","B",d), ("r","s","B",d,"A"))]
    pairs = list(combinations(range(5), 2))
    counts = Counter()
    histogram = Counter()
    seen = set()
    forced = {}
    for sol in g.fillings(local, external):
        assert key(sol) not in seen
        seen.add(key(sol))
        histogram[len(sol)] += 1
        g.check(local + external, sol + external)
        for i, j in pairs:
            if traversal(sol, ports[i], ports[j]):
                counts[i, j] += 1
                if (i, j) in ((0, 2), (3, 4)):
                    forced[i, j] = set(sol)
    assert {p for p in pairs if counts[p] == 0} == {(1, 3), (1, 4)}
    assert forced[3, 4] == set(local) and not forced[3, 4] & forced[0, 2]
    assert predicted(m) == (len(seen), [counts[p] for p in pairs])
    print(f"m={m}: {len(seen)} local meshes by size {dict(sorted(histogram.items()))}, "
          f"pair counts {[counts[p] for p in pairs]}, whole cone path verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    cut_example()
    for length in (2, 3, 4, 5, 6):
        obstruction(length)
    for length in (8, 15):
        example(length)
    print("longer samples: exact facets and whole-cone paths at m=8,15")
