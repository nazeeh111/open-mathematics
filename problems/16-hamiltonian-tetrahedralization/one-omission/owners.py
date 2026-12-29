#!/usr/bin/env python3
"""Check the exact set of lost cone cells for alternative owners of facets."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations

from check import GAP, check_sphere, edge, incidence, seed
from geometry import area, harmonic, orientation, perturb, spatial, supports


RIM = "khilt"


def key(t):
    return tuple(sorted(t))


class Drawing:
    def __init__(self, weight):
        F = seed()
        self.disk = {t for t in F if "p" not in t}
        self.sites = set().union(*self.disk)
        pos, weights, _ = harmonic(check_sphere(F), weight)
        rows = spatial(self.disk, pos, weights)
        supports(F, rows)
        self.rows, _ = perturb(rows, F, {})

    @lru_cache(None)
    def left(self, i, j, k):
        if k in (i, j):
            return 0
        d = area(self.rows, i, j, k)
        assert d != 0
        return 1 if d > 0 else -1

    @lru_cache(None)
    def side(self, i, j, k, v):
        d = orientation(self.rows, i, j, k, v)
        assert d != 0
        return 1 if d > 0 else -1

    def pierces(self, x, y, i, j, k):
        return (self.side(i, j, k, x) != self.side(i, j, k, y)
                and self.side(x, y, i, j) == self.side(x, y, j, k)
                == self.side(x, y, k, i))

    def crosses(self, a, b, c, d):
        f = self.left
        return f(a, b, c)*f(a, b, d) < 0 and f(c, d, a)*f(c, d, b) < 0

    def inside(self, x, t):
        a, b, c = t
        f = self.left
        return x not in t and f(a, b, x) == f(b, c, x) == f(c, a, x)

    def overlap(self, t, s):
        """Strict interior intersection by the separating axes of the two triangles."""
        for f, g in ((t, s), (s, t)):
            for i, j in combinations(f, 2):
                k, = f - {i, j}
                if not any(self.left(i, j, v) == self.left(i, j, k) for v in g):
                    return False
        return True

    def complete(self, fixed):
        vertices = sorted(set(RIM).union(*fixed))
        edges = set(incidence(fixed))
        for i, j in combinations(vertices, 2):
            if all(not self.crosses(i, j, *e) for e in edges):
                edges.add(edge(i, j))
        assert len(edges) == 3*len(vertices) - 3 - len(RIM)
        result = set()
        for t in map(frozenset, combinations(vertices, 3)):
            if all(frozenset(e) in edges for e in combinations(t, 2)):
                if not any(self.inside(v, t) for v in vertices):
                    result.add(t)
        assert fixed <= result and len(result) == 2*len(vertices) - 2 - len(RIM)
        return result

    def trial(self, start, w):
        # Find the unique projected crossing or the corner inside the other triangle.
        assert w in self.sites - start
        negative = set()
        for x in start:
            y, z = start - {x}
            if self.left(y, z, x) != self.left(y, z, w):
                negative.add(x)
        assert len(negative) in (1, 2)
        single = len(negative) == 1
        x, = negative if single else start - negative
        y, z = sorted(start - {x})
        opposite = frozenset((w, y, z))
        targets = {start, opposite} if single else {opposite}
        lost = {t for t in self.disk if any(self.overlap(t, u) for u in targets)}
        keep = self.disk - lost
        T = self.complete(keep | targets)
        steps = []
        missing = self.sites - set().union(*T)
        for v in sorted(missing, key=lambda i: (i != x, i)):
            t, = [s for s in T if self.inside(v, s)]
            if not single and not steps:
                assert t == opposite and v == x
            assert self.pierces("p", v, *t)
            T.remove(t)
            T.update(frozenset(e) | {v} for e in combinations(t, 2))
            steps.append(("p", v, *t, False))
            assert keep | {start} <= T
        departed = set()
        while T != self.disk:
            I = incidence(T)
            assert departed.isdisjoint(I)
            for e in sorted(I, key=key):
                if len(I[e]) == 1:
                    continue
                a, b = sorted(e)
                c, d = sorted(set().union(*I[e]) - e)
                if self.pierces(a, b, "p", c, d):
                    assert self.crosses(a, b, c, d)
                    T.difference_update(I[e])
                    T.update([edge(c, d) | {a}, edge(c, d) | {b}])
                    steps.append((a, b, "p", c, d, True))
                    departed.add(e)
                    assert keep | {start} <= T
                    break
            else:
                raise AssertionError("No descending diagonal found")
        steps.reverse()
        if single:
            steps.append((x, w, "p", y, z, True))
        old = {t | {"p"} for t in self.disk}
        cells = old.copy()
        for i, j, a, b, c, forward in steps:
            assert self.pierces(i, j, a, b, c)
            assert (start | {"p"}) in cells
            two = {frozenset((a, b, c, v)) for v in (i, j)}
            three = {edge(i, j) | frozenset(e) for e in combinations((a, b, c), 2)}
            before, after = (two, three) if forward else (three, two)
            assert before <= cells and after.isdisjoint(cells)
            cells.difference_update(before)
            cells.update(after)
            assert {f | {"p"} for f in keep} <= cells
        assert (start | {w}) in cells
        assert old - cells == {f | {"p"} for f in lost}
        return ("2-to-3" if single else "3-to-2"), len(lost), len(steps)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="check every facet of the seed disk")
    options = parser.parse_args()
    for k in (1, 100):
        drawing = Drawing(k)
        results = [drawing.trial(t, w) for t in (drawing.disk if options.all else {GAP})
                   for w in drawing.sites - t]
        counts = Counter(kind for kind, _, _ in results)
        print(f"k={k}  owners={len(results)}  last flips={dict(sorted(counts.items()))}  "
              f"max loss={max(loss for _, loss, _ in results)}  "
              f"max steps={max(steps for _, _, steps in results)}")
