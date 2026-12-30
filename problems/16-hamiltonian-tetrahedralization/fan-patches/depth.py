"""Exact convex-fan constructions and the three-round exclusion at m = 8."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from patches import orient
from strips import has_path

A, B = -2, -1


def cell(*v):
    assert len(v) == len(set(v)) == 4
    return tuple(sorted(v))


def initial(m):
    return {cell(A, B, i, i+1) for i in range(m)}


def spatial(m, model):
    """Coordinates with [Aijk] positive. In the two quartics the inflection
    of the third divided differences lies inside the last large block.
    """
    if model == "moment":
        t = {A: 0, B: m+2} | {i: i+1 for i in range(m+1)}
        return {i: (x, x*x, x**3) for i, x in t.items()}
    h = max(100, (m+1)**2+1)
    pole = 10**15
    pts = {A: (0, 0, pole), B: (0, 0, -pole)}
    top = 1 << ((m-1).bit_length()-1)
    center = m-top//2
    for i in range(m+1):
        x = i-center
        coeff = {"mixed": 2, "flat": 1, "planar": 0}[model]
        z = (coeff*x**4 + (top//4 if model == "flat" else 1)*x**3) if coeff else 0
        pts[i] = (i+1, h-(i+1)**2, z)
    return pts


def det(pts, v):
    return orient(*(pts[x] for x in v))


def supports(pts, m):
    triangles = [(A, B, 0), (A, B, m)]
    triangles.extend((p, i, i+1) for p in (A, B) for i in range(m))
    for f in triangles:
        values = [det(pts, f+(u,)) for u in pts if u not in f]
        assert min(values) > 0 or max(values) < 0, (f, values)
    for tri in combinations(range(m+1), 3):
        assert det(pts, (A,)+tri) > 0 > det(pts, (B,)+tri)


def circuit(pts, five):
    """The two sets of tetrahedra in a uniform five-site circuit."""
    pos, neg = set(), set()
    for i in range(5):
        facet = five[:i]+five[i+1:]
        value = (-1)**i * det(pts, facet)
        if not value:
            return None
        (pos if value > 0 else neg).add(facet)
    assert sorted((len(pos), len(neg))) == [2, 3]
    return pos, neg


def validate(pts, m, plan, path):
    mesh = initial(m)
    assert set(plan) == set(range(1, len(plan)+1))
    work = 0
    for r in range(1, len(plan)+1):
        old_all, new_all = set(), set()
        for old, new in plan[r]:
            five = tuple(sorted(set().union(*old)))
            assert len(five) == 5
            pair = circuit(pts, five)
            assert pair in ((old, new), (new, old)), (five, old, new, pair)
            assert old <= mesh and old.isdisjoint(old_all)
            assert new.isdisjoint(new_all | mesh)
            old_all |= old
            new_all |= new
            work += 1
        mesh = (mesh-old_all) | new_all
    assert set(path) == mesh and len(path) == len(mesh)
    assert {A, B, 0} <= set(path[0]) and {A, 0, 1} <= set(path[-1])
    assert all(len(set(x+y)) == 5 for x, y in zip(path, path[1:]))
    return len(plan), work


class Schedule:
    def __init__(self, pts, m):
        self.pts = pts
        self.m = m
        self.plan = defaultdict(list)
        self.cases = Counter()

    def merge(self, i, j, k, r):
        self.plan[r].append((
            {cell(A, B, i, j), cell(A, B, j, k)},
            {cell(A, B, i, k), cell(A, i, j, k), cell(B, i, j, k)}))

    def comb(self, i, k):
        left, right = [], []
        for j in range(i+1, k):
            self.merge(i, j, j+1, j-i)
            left.append(cell(A, i, j, j+1))
            right.append(cell(B, i, j, j+1))
        return left[::-1]+right, k-i-1

    def perfect(self, i, k):
        j = (k-i).bit_length()-1
        assert k-i == 1 << j
        if j <= 1:
            return self.comb(i, k)
        w = (k-i)//4
        rim = [i+a*w for a in range(5)]
        children = {tuple(rim[t:t+2]): self.perfect(*rim[t:t+2])[0] for t in range(4)}
        self.merge(*rim[:3], j-1)
        self.merge(*rim[2:], j-1)
        self.merge(i, i+2*w, k, j)
        return self.switches(rim, children, j), j

    def switches(self, rim, children, j):
        def labels(t):
            return tuple(rim[int(x)] for x in t)

        def bracket(t):
            return det(self.pts, labels(t))

        if not bracket("0124"):
            self.cases["reversed"] += 1
            rim.reverse()
        sign = bracket("0124")
        assert sign
        a, b = (A, B) if sign * bracket_with_pole(self.pts, A, rim) > 0 else (B, A)
        poles = {"A": a, "B": b}

        def tet(t):
            if t[0] in poles:
                return cell(poles[t[0]], *labels(t[1:]))
            return cell(*labels(t))

        def flip(r, old, new):
            self.plan[r].append(({tet(x) for x in old.split()}, {tet(x) for x in new.split()}))

        flip(j+1, "B012 B024", "B014 B124 0124")
        same = sign*bracket("0234") > 0
        self.cases[("together" if same else "serial", j > 2)] += 1
        if same:
            flip(j+1, "A024 A234", "A023 A034 0234")
            if j == 2:
                order = "A034 A023 A012 0124 0234 B234 B124 B014"
            else:
                order = "A034 34 B234 23 A023 0234 0124 B124 12 A012 01 B014"
        elif j == 2:
            flip(j+2, "A012 A024 0124", "A014 A124")
            order = "A014 A124 A234 B234 B124 B014"
        else:
            assert sign * bracket("1234") < 0
            flip(j+2, "B124 B234", "B123 B134 1234")
            order = "A024 0124 1234 B134 34 A234 23 B123 12 A012 01 B014"
        route = []
        for t in order.split():
            if len(t) == 2:
                branch = children[tuple(sorted(labels(t)))]
                route.extend(branch if A in route[-1] else branch[::-1])
            else:
                route.append(tet(t))
        return route if a == A else route[::-1]

    def run(self, fast, split=False):
        """Place the largest attached tree at the top, then work inwards."""
        m = self.m
        rounds = (m-1).bit_length() if fast else capacity_depth(m)
        right, levels = m, []
        for i in range(rounds, 0, -1):
            if right == 1:
                break
            size = (1 << ((right-1).bit_length()-1)) if fast else min(right-1, i)
            if split and not levels:
                assert fast and rounds >= 2 and m <= 3*(1 << (rounds-2))
                size = 1 << (rounds-2)
            left = right-size
            branch, height = (self.perfect if fast else self.comb)(left, right)
            levels.append((left, right, branch, height))
            right = left
        assert right == 1
        current = 0
        for left, right, _, height in reversed(levels):
            current = max(current, height)+1
            self.merge(0, left, right, current)
        assert current == rounds
        pole = B if len(levels) % 2 else A
        route = [cell(A, B, 0, m)]
        for left, right, branch, _ in levels:
            route.append(cell(pole, 0, left, right))
            route.extend(branch if pole == A else branch[::-1])
            pole = B if pole == A else A
            route.append(cell(pole, 0, left, right))
        return validate(self.pts, m, self.plan, route)


def bracket_with_pole(pts, p, rim):
    return det(pts, (p, *rim[:3]))


def capacity_depth(m):
    d = 0
    while 1+comb(d+1, 2) < m:
        d += 1
    return d


def eight():
    """Enumerate every schedule halving 8,4,2 sectors on the quartic.
    No reliance on the five-site table or a predetermined flip order.
    """
    pts = spatial(8, "mixed")
    circuits = [circuit(pts, f) for f in combinations(sorted(pts), 5)]
    assert all(circuits)
    states = {frozenset(initial(8))}
    axial = lambda mesh: sum((A in t and B in t) for t in mesh)
    counts = []
    for target in [4, 2, 1]:
        next_states = set()
        for state in states:
            possible = []
            for pair in circuits:
                for old, new in (pair, pair[::-1]):
                    if old <= state and new.isdisjoint(state):
                        possible.append((old, new))

            def subsets(i, used, new_cells):
                if i == len(possible):
                    result = (state-used) | new_cells
                    if axial(result) == target:
                        next_states.add(frozenset(result))
                    return
                old, new = possible[i]
                subsets(i+1, used, new_cells)
                if used.isdisjoint(old) and new_cells.isdisjoint(new):
                    subsets(i+1, used | old, new_cells | new)
            subsets(0, set(), set())
        states = next_states
        counts.append(len(states))
    for mesh in states:
        start, = [t for t in mesh if {A, B, 0} <= set(t)]
        end, = [t for t in mesh if {A, 0, 1} <= set(t)]
        assert not has_path(sorted(mesh), start, end)
    assert counts == [1, 1, 12]
    print("Halving states:", counts, "none has a passage")


def main():
    assert __debug__, "Run without -O"
    cases = Counter()
    for m in range(2, 34):
        for model in ("moment", "mixed", "flat", "planar"):
            pts = spatial(m, model)
            supports(pts, m)
            got = Schedule(pts, m).run(fast=False)
            assert got == (capacity_depth(m), m-1)
            if model != "planar":
                schedule = Schedule(pts, m)
                d, work = schedule.run(fast=True)
                cases.update(schedule.cases)
                h = (m-1).bit_length()
                assert h <= d <= h+1
                assert 3*work <= 5*(m-1)
                if h >= 2 and m <= 3*(1 << (h-2)):
                    d2, w2 = Schedule(pts, m).run(fast=True, split=True)
                    assert d2 == h and 3*w2 <= 5*(m-1)
                if model == "moment":
                    assert d == h
                if model == "mixed" and m == 8:
                    assert d == 4
    assert all(cases[x, y] for x in ("together", "serial") for y in (False, True))
    assert cases["reversed"]
    print("Schedules checked for 2 through 33 sectors")
    print("Five-site cases:", dict(cases))
    eight()


if __name__ == "__main__":
    main()
