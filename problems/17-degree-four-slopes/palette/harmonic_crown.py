#!/usr/bin/env python3
"""Exact exclusion of harmonic drawings of the 5-crown.

A proper four-slope quartic drawing has at least eight hull corners: a
supporting line parallel to any palette direction cannot expose just one
corner, since that corner must use all four slopes. Thus at least four
corners have one bipartition color. Of their six pair segments, at most
four can contain a noncorner vertex of the opposite color, since there
are at most two noncorners, and each meets at most two such segments.
Label a remaining pair 0, 1 and the two other same-color corners 2, 3.
The dihedral symmetries of the harmonic palette and uniform scaling
normalize 0 and 1 to (0,0) and (1,t), with 0 <= t <= 1.

The common neighbors 7, 8, 9 have nonparallel edges to 0, 1. Vertices 2
and 3 use two already placed neighbors and are corners, hence no repeat
among their incident directions. Each later vertex has at least three
prior neighbors, so some pair has nonparallel incident edges. Therefore
all placements are covered by the stated order and line intersections.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations

DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, -1))
ORDER = (0, 1, 7, 8, 9, 2, 3, 5, 6, 4)
CORNERS = frozenset((0, 1, 2, 3))
EDGES = tuple((u, v + 5) for u in range(5) for v in range(5) if u != v)
EARLIER = {v: tuple(u for u in ORDER[:i] if (min(u, v), max(u, v)) in EDGES)
           for i, v in enumerate(ORDER)}
NORMALIZATION = 1 << (len(ORDER) - 2)


def difference(p, q):
    return p[0] - q[0], p[1] - q[1]


def determinant(p, q):
    return p[0] * q[1] - p[1] * q[0]


@cache
def slope(p, q):
    x, y = difference(q, p)
    if not y:
        return 0
    if not x:
        return 1
    if x == y:
        return 2
    return 3 if x == -y else None


@cache
def between(p, q, r):
    if r == p or r == q:
        return False
    return (r[0] - p[0]) * (r[0] - q[0]) + (r[1] - p[1]) * (r[1] - q[1]) < 0 and (
        determinant(difference(q, p), difference(r, p)) == 0
    )


@cache
def intersections(p, q):
    delta = difference(q, p)
    points = set()
    for a, b in combinations(DIRECTIONS, 2):
        for u, v in ((a, b), (b, a)):
            den = determinant(u, v)
            distance, remainder = divmod(determinant(delta, v), den)
            assert not remainder
            points.add((p[0] + distance*u[0], p[1] + distance*u[1]))
    return points - {p, q}


def crown_search(x, y):
    """Try the ratio y/x between the two selected same-side corners."""
    if not 0 <= y <= x or x <= 0:
        raise ValueError("Require x>0 and 0≤y≤x")
    for fn in (slope, between, intersections):
        fn.cache_clear()
    # Each of the eight extensions can divide by at most two.
    points = {0: (0, 0), 1: (NORMALIZATION*x, NORMALIZATION*y)}
    used = {v: set() for v in CORNERS}
    placed_edges = []
    visits = [0] * (len(ORDER) + 1)

    def extend(i):
        visits[i] += 1
        if i == len(ORDER):
            return dict(points)
        vertex = ORDER[i]
        neighbors = EARLIER[vertex]
        anchors = list(combinations(neighbors if len(neighbors) == 2 else neighbors[:3], 2))
        candidates = {p for a, b in anchors for p in intersections(points[a], points[b])}
        for point in sorted(candidates):
            if point in points.values():
                continue
            directions = [slope(point, points[a]) for a in neighbors]
            if None in directions:
                continue
            if vertex in CORNERS and len(set(directions)) != len(directions):
                continue
            if any(a in CORNERS and d in used[a] for a, d in zip(neighbors, directions)):
                continue
            if any(between(points[a], points[b], point) for a, b in placed_edges):
                continue
            if any(between(point, points[a], q) for a in neighbors for b, q in points.items() if b != a):
                continue
            points[vertex] = point
            placed_edges.extend((vertex, a) for a in neighbors)
            for a, d in zip(neighbors, directions):
                if a in CORNERS:
                    used[a].add(d)
                if vertex in CORNERS:
                    used[vertex].add(d)
            result = extend(i + 1)
            if result:
                return result
            for a, d in zip(neighbors, directions):
                if a in CORNERS:
                    used[a].remove(d)
                if vertex in CORNERS:
                    used[vertex].remove(d)
            del placed_edges[-len(neighbors):]
            del points[vertex]
        return None

    return extend(2), visits


# A symbolic point stores (x constant, x coefficient, y constant, y coefficient).
def affine_difference(q, p):
    return tuple(a - b for a, b in zip(q, p))


def linear_root(line):
    a, b = line
    return Fraction(-a, b) if b else None


@cache
def affine_slopes(p, q):
    x, xt, y, yt = affine_difference(q, p)
    return (y, yt), (x, xt), (x - y, xt - yt), (x + y, xt + yt)


@cache
def symbolic_intersections(p, q):
    dx, dxt, dy, dyt = affine_difference(q, p)
    result = set()
    for a, b in combinations(DIRECTIONS, 2):
        for u, v in ((a, b), (b, a)):
            denominator = determinant(u, v)
            c, r = divmod(determinant((dx, dy), v), denominator)
            d, s = divmod(determinant((dxt, dyt), v), denominator)
            assert not r and not s
            result.add((p[0] + c*u[0], p[1] + d*u[0], p[2] + c*u[1], p[3] + d*u[1]))
    return result - {p, q}


@cache
def symbolic_block(p, q, r):
    """Return the two strict-between forms only for identically collinear triples."""
    x, a, y, b = affine_difference(q, p)
    u, c, v, d = affine_difference(r, p)
    if x*v != y*u or a*v + x*d != b*u + y*c or a*d != b*c:
        return None
    if x or a:
        return (u, c), (u - x, c - a)
    return (v, d), (v - y, d - b)


def remove_blocked(intervals, forms, walls):
    if forms is None:
        return intervals
    roots = tuple(root for form in forms if (root := linear_root(form)) is not None)
    result = []
    for low, high in intervals:
        interior_roots = sorted({root for root in roots if low < root < high})
        walls.update(interior_roots)
        cuts = [low, *interior_roots, high]
        for a, b in zip(cuts, cuts[1:]):
            sample = (a + b) / 2
            first, second = (u + v*sample for u, v in forms)
            if first * second >= 0:
                result.append((a, b))
    return result


def generic_sweep():
    """Exhaust open intervals, recording parameters that can restore pruned branches.

    A missing slope identity can only become legal at an affine root.
    Repeated corner directions or identically coincident points can never
    become legal. A nonidentical point-line incidence can only remove
    individual parameters, so ignoring it gives a conservative search.
    Identically collinear triples restrict the open cell by strict-between
    tests, whose affine roots are recorded for separate exact replay.
    """
    points = {0: (0, 0, 0, 0), 1: (NORMALIZATION, 0, 0, NORMALIZATION)}
    used = {v: set() for v in CORNERS}
    placed_edges = []
    visits = [0] * (len(ORDER) + 1)
    walls = {Fraction(0), Fraction(1)}

    def extend(i, intervals):
        visits[i] += 1
        if i == len(ORDER):
            raise AssertionError(f"A generic drawable cell survived: {intervals}")
        vertex = ORDER[i]
        neighbors = EARLIER[vertex]
        anchors = combinations(neighbors if len(neighbors) == 2 else neighbors[:3], 2)
        candidates = {p for a, b in anchors for p in symbolic_intersections(points[a], points[b])}
        for point in sorted(candidates):
            if point in points.values():
                continue
            directions = []
            for a in neighbors:
                forms = affine_slopes(point, points[a])
                if (0, 0) in forms:
                    directions.append(forms.index((0, 0)))
                else:
                    for form in forms:
                        root = linear_root(form)
                        if root is not None and any(low < root < high for low, high in intervals):
                            walls.add(root)
                    break
            if len(directions) != len(neighbors):
                continue
            if vertex in CORNERS and len(set(directions)) != len(directions):
                continue
            if any(a in CORNERS and d in used[a] for a, d in zip(neighbors, directions)):
                continue
            allowed = intervals
            for a, b in placed_edges:
                allowed = remove_blocked(allowed, symbolic_block(points[a], points[b], point), walls)
                if not allowed:
                    break
            if not allowed:
                continue
            for a in neighbors:
                for b, q in points.items():
                    if b != a:
                        allowed = remove_blocked(allowed, symbolic_block(point, points[a], q), walls)
                    if not allowed:
                        break
                if not allowed:
                    break
            if not allowed:
                continue
            points[vertex] = point
            placed_edges.extend((vertex, a) for a in neighbors)
            for a, d in zip(neighbors, directions):
                if a in CORNERS:
                    used[a].add(d)
                if vertex in CORNERS:
                    used[vertex].add(d)
            extend(i + 1, allowed)
            for a, d in zip(neighbors, directions):
                if a in CORNERS:
                    used[a].remove(d)
                if vertex in CORNERS:
                    used[vertex].remove(d)
            del placed_edges[-len(neighbors):]
            del points[vertex]

    extend(2, [(Fraction(0), Fraction(1))])
    return sorted(walls), visits


def verify(points):
    assert len(set(points.values())) == 10
    used = set()
    for u, v in EDGES:
        direction = slope(points[u], points[v])
        assert direction is not None
        used.add(direction)
        assert all(not between(points[u], points[v], p) for w, p in points.items() if w not in (u, v))
    assert used == set(range(4))


def verify_decagon():
    """Verify a four-direction realization on a regular decagon over Q(phi)."""
    zero, one, phi = (0, 0), (1, 0), (0, 1)

    def multiply(a, b):
        return a[0]*b[0] + a[1]*b[1], a[0]*b[1] + a[1]*b[0] + a[1]*b[1]

    def displacement(p, q):
        return tuple(difference(a, b) for a, b in zip(p, q))

    def cross(a, b):
        return difference(multiply(a[0], b[1]), multiply(a[1], b[0]))

    # Recurrence for sin(k*pi/5)/sin(pi/5), starting with k=-1,0.
    sine = [(-1, 0), zero]
    for _ in range(9):
        sine.append(difference(multiply(phi, sine[-1]), sine[-2]))
    decagon = [(difference(zero, sine[k]), sine[k+1]) for k in range(10)]
    assert len(set(decagon)) == 10 and decagon[0] == (one, zero)
    assert all(cross(displacement(q, p), displacement(r, p)) != zero
               for p, q, r in combinations(decagon, 3))
    points = [decagon[2*i] for i in range(5)] + [decagon[(1-2*i) % 10] for i in range(5)]
    directions = []
    for u, v in EDGES:
        vector = displacement(points[v], points[u])
        if all(cross(vector, other) != zero for other in directions):
            directions.append(vector)
    assert len(directions) == 4


if __name__ == "__main__":
    verify_decagon()
    print("Verified an exact four-direction crown on a regular decagon.", flush=True)
    walls, visits = generic_sweep()
    print(f"No open cell survives; visits {visits}", flush=True)
    print(f"Checking {len(walls)} rational walls: {', '.join(map(str, walls))}", flush=True)
    for t in walls:
        drawing, visits = crown_search(t.denominator, t.numerator)
        if drawing:
            verify(drawing)
            raise AssertionError(f"Wall {t} admits a proper drawing: {drawing}")
    print("No proper harmonic drawing on an open cell or at any exceptional wall.")
