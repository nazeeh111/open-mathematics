"""Exact companion checks for Full angular fans (Python 3.10 or later).

Run python3 -B verify.py. Only the initial proposal for the circular
coordinates uses floating point. No tolerances enter any sign test.
"""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product, zip_longest
from math import cos, lcm, pi, sin

if not __debug__:
    raise RuntimeError("Run without -O. The verifier uses assertions.")


# The six-periodic second differences in the paper.
Y = (6, -8, 40, -8, 40, -8)
Z = (8, 40, -16, 12, -16, 40)


class Polynomial:
    """Rational polynomials in t, with c = (5 + t)/3."""

    def __init__(self, *coefficients):
        self.coefficients = tuple(coefficients)

    def __add__(self, other):
        rhs = polynomial(other).coefficients
        return Polynomial(*(a + b for a, b in
                            zip_longest(self.coefficients, rhs, fillvalue=0)))

    __radd__ = __add__

    def __mul__(self, other):
        lhs, rhs = self.coefficients, polynomial(other).coefficients
        result = [0] * (len(lhs) + len(rhs) - 1)
        for i, a in enumerate(lhs):
            for j, b in enumerate(rhs):
                result[i + j] += a * b
        return Polynomial(*result)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def bound(self):
        """Lower bound on [0,1] from the constant and negative terms."""
        first, *rest = self.coefficients
        return first + sum(min(0, v) for v in rest)


def polynomial(value):
    return value if isinstance(value, Polynomial) else Polynomial(value)


def check_table():
    c = Polynomial(Fraction(5, 3), Fraction(1, 3))
    # Triangle, coefficients on Y and Z, interval start, seed index,
    # two seed values, negative recentered index (if any), lower bound.
    rows = [
        ("012", 5, 1, -3, 0, 0, 0, None, 38),
        ("123", 2, 5, 0, 1, 0, 0, None, 44),
        ("135", 8-3*c, 20-2*c, 0, 1, 0, 88, None, 88),
        ("234", 3, 2, 0, 2, 0, 0, None, 88),
        ("a01", 0, 1, -3, 0, 0, 0, None, 8),
        ("a15", 0, c*c-2, 0, 1, 0, 16*c-12, None, 8),
        ("b24", c, 0, 0, 2, 0, 8, None, 8),
        ("468", 40+4*c, 8-3*c, -3, 0, 0, 152, None, 152),
        ("b48", c*c-2, 0, -3, 0, 16-6*c, 8*c-6, None, 4),
        ("b01", 1, 0, -3, 0, 0, 0, 2, 2),
        ("b23", 1, 0, 0, 2, 0, 0, 4, 8),
        ("a23", 0, 1, 0, 2, 0, 0, 1, 4),
        ("a13", 0, c, 0, 1, 0, 16, 5, 4),
        ("b46", c, 0, -3, 0, 0, 6*c-8, 2, 2),
    ]
    for face, lam, mu, u, j, first, second, below, expected in rows:
        for pole, weight in (("a", lam), ("b", mu)):
            p = polynomial(weight)
            if pole in face:
                assert not any(p.coefficients)
            else:
                assert p.bound() > 0
        offset = 6 if face in {"468", "b48", "b46"} else 0
        zeros = {int(label)-offset for label in face if label.isdigit()}
        v = u + 6
        g = {j: polynomial(first), j+1: polynomial(second)}
        for step, start, stop in ((1, j+1, v+1), (-1, j, u-1)):
            for i in range(start, stop, step):
                g[i+step] = c*g[i] - g[i-step] + lam*Y[i % 6] + mu*Z[i % 6]
        assert all(not any(g[i].coefficients) for i in zeros), face
        loss = -g[below] if below is not None else 0
        tests = [g[u-1]-g[u+1]-loss, g[v+1]-g[v-1]-loss]
        tests.extend(-g[i] if i == below else g[i]
                     for i in range(u, v+1) if i not in zeros)
        result = min(p.bound() for p in tests)
        assert result == expected > 0, (face, result)
    print("Plane tests:", len(rows), "polynomial bounds verified")


def determinant(A, B, C, D):
    """The determinant of four homogeneous rows by complementary minors."""
    a, b, c, d = A
    e, f, g, h = B
    i, j, k, l = C
    m, n, o, p = D
    return ((a*f-b*e)*(k*p-l*o) - (a*g-c*e)*(j*p-l*n)
            + (a*h-d*e)*(j*o-k*n) + (b*g-c*f)*(i*p-l*m)
            - (b*h-d*f)*(i*o-k*m) + (c*h-d*g)*(i*n-j*m))


def interpolate(d, cell, label, heights):
    """Numerator of a linear interpolant, with denominator d(*cell)."""
    return sum(heights[u] * d(*cell[:j], label, *cell[j+1:])
               for j, u in enumerate(cell))


def check_six_points():
    rows = [(1, 0, 0, 1), (0, 1, 1, 1), (-3, -1, 0, 1),
            (1, -3, 1, 1), (0, 0, -1, 1), (0, 0, 1, 1)]
    a, b = 4, 5
    labels = range(6)
    h = [1, 1, 3, 3, 0, 0]

    def d(*indices):
        return determinant(*(rows[i] for i in indices))

    def slack(cell, i):
        return h[i] - Fraction(interpolate(d, cell, i, h), d(*cell))

    expected = {tuple(sorted((a, b, i, (i+1) % 4))) for i in range(4)}
    event = (0, 1, 3, b)
    lower = set()
    for cell in combinations(labels, 4):
        assert d(*cell)
        if all(slack(cell, i) > 0 for i in labels if i not in cell):
            lower.add(cell)
    assert lower == expected | {event}
    assert (slack(event, a), slack(event, 2)) == (10, 27)
    # The following linear form has the four specified heights.
    assert all(6*x + y + 5*z - 5 == h[i] for i, (x, y, z, _) in
               enumerate(rows) if i in event)

    def facets(time):
        moved = [(x, y, z, 1 + height*time)
                 for (x, y, z, _), height in zip(rows, h)]
        faces = set()
        for f in combinations(labels, 3):
            values = [determinant(*(moved[u] for u in (*f, i)))
                      for i in labels if i not in f]
            if max(values) < 0 or min(values) > 0:
                faces.add(f)
        return faces

    before, after = facets(1), facets(0)
    assert len(before) == len(after) == 8
    assert before - after == {(0, 1, b), (0, 3, b)}
    assert after - before == {(1, 3, b), (0, 1, 3)}
    assert all(not {a, b} <= set(f) for f in before | after)
    # At t = 1/5, scale the moving rows by five.
    meeting = [(5*x, 5*y, 5*z, 5 + height)
               for (x, y, z, _), height in zip(rows, h)]
    assert determinant(*(meeting[i] for i in event)) == 0
    print("Six vertices: b0 gives way to 13 at t = 1/5")


def coordinates(k, ring):
    """Propose integer rows, perturb rationally and clear denominators."""
    if ring:
        assert k >= 2
        theta = pi / (3*k)

        def values(d):
            return [sum(d[(i+j) % 6] * cos((3-abs(j))*theta)
                        for j in range(-2, 4)) / (2*sin(theta)*sin(3*theta))
                    for i in range(6)]

        ys, zs = values(Y), values(Z)
        rows = [tuple(round(10**10 * w) for w in
                      (cos(i*theta), sin(i*theta), ys[i % 6], zs[i % 6]))
                for i in range(6*k)]
    else:
        assert k >= 1

        def values(d):
            seq = [8, 8 + d[0]//2]
            for i in range(1, 6*k):
                seq.append(2*seq[-1] - seq[-2] + d[i % 6])
            return seq

        rows = [(1, i, y, z)
                for i, (y, z) in enumerate(zip(values(Y), values(Z)))]

    # The first nonzero coefficient in every four-row determinant
    # controls its sign at 1/M. The top coefficient is Vandermonde
    # or a nonzero minor as proved in the paper.
    C = max(len(rows)**3, max(abs(x) for row in rows for x in row))
    M = 1 + 384*C**4
    rows = [tuple(M*x + i**j for j, x in enumerate(row))
            for i, row in enumerate(rows, 1)]
    heights = [10**24 * (1 if ring else (i-1)**2) + i**4
               for i in range(1, len(rows)+1)]
    rows.extend([(0, 0, 1, 0), (0, 0, 0, 1)])
    assert all(y + z > 0 for _, _, y, z in rows)
    return rows, heights + [0, 0]

def adjacent(first, second):
    return len(set(first) & set(second)) == 3


def check_example(k, ring):
    rows, h = coordinates(k, ring)
    n = len(rows)
    a, b = n-2, n-1
    labels = range(n)

    @cache
    def d(*indices):
        return determinant(*(rows[i] for i in indices))

    def label(block, char):
        if char == "a":
            return a
        if char == "b":
            return b
        i = 6*block + int(char)
        if ring:
            return i % a
        assert i < a
        return i

    def cell(block, word):
        return tuple(sorted(label(block, char) for char in word))

    def cells(block, words):
        return [cell(block, word) for word in words.split()]

    def opposite(block, face, old, new):
        """There is exactly one label opposite the known tetrahedron."""
        f = cell(block, face)
        i, j = label(block, old), label(block, new)
        side = d(*f, i)
        for v in labels:
            if v not in f:
                value = side * d(*f, v)
                assert (value < 0 if v == j else value > 0), (block, face, v)

    fan, blocks, joins = [], [], []
    for s in range(k):
        local = cells(s, "ab01 ab12 ab23 ab34 ab45 ab56")
        fan.extend(local)
        blocks.append(local + cells(s, "b012 b234 b456 a123 a135 a345"))
        for test in [("b01", "a", "2"), ("b23", "a", "4"),
                     ("b56", "a", "4"), ("a23", "b", "1"),
                     ("a34", "b", "5"), ("a13", "2", "5")]:
            opposite(s, *test)
        if ring or s < k-1:
            opposite(s, "b46", "5", "8")
            joins.append(cell(s, "b468"))

    assert all(d(a, b, i, (i+1) % a) > 0 for i in range(6*k))
    if ring:
        # Short positive gaps and one upward crossing of the horizontal
        # axis certify one full turn in the proposed cyclic order.
        assert rows[0][0] > 0 and rows[0][1] > 0
        assert sum(rows[i][1] < 0 <= rows[(i+1) % a][1] for i in range(a)) == 1
    else:
        assert all(d(a, b, i, j) > 0 for i, j in combinations(range(a), 2))

    def boundary(mesh):
        side = defaultdict(list)
        for t in mesh:
            assert d(*t)
            for v in t:
                f = tuple(i for i in t if i != v)
                side[f].append(d(*f, v))
        outer = set()
        for f, owners in side.items():
            if len(owners) == 1:
                assert all(owners[0]*d(*f, v) > 0 for v in labels if v not in f)
                outer.add(f)
            else:
                assert len(owners) == 2 and owners[0]*owners[1] < 0
        assert len(outer) == 2*n - 4
        return outer

    raw = [t for block in blocks for t in block] + joins
    assert len(raw) == len(set(raw)) == 13*k - int(not ring)
    hull = boundary(raw)
    expected = set()
    for s in range(k):
        expected.update(cells(s, "012 123 135 234 345 456 a01 a15 a56 b24"))
        if ring or s < k-1:
            expected.update(cells(s, "468 b48"))
    if not ring:
        expected.update(cells(0, "ab0 b02"))
        expected.update(cells(k-1, "ab6 b46"))
    assert hull == expected
    edges = {e for f in hull for e in combinations(f, 2)}
    triples = {t for t in combinations(labels, 3)
               if all(e in edges for e in combinations(t, 2))}
    assert triples == hull and set(labels) == set().union(*hull)
    if n <= 35:
        neighbors = [{x for e in edges if i in e for x in e if x != i}
                     for i in labels]
        for deleted in combinations(labels, 3):
            rest = set(labels) - set(deleted)
            todo = [rest.pop()]
            while todo:
                new = neighbors[todo.pop()] & rest
                todo.extend(new)
                rest -= new
            assert not rest

    def slack_numerator(t, v, weights):
        return weights[v]*d(*t) - interpolate(d, t, v, weights)

    def lower(t, weights):
        return all(slack_numerator(t, v, weights)*d(*t) > 0
                   for v in labels if v not in t)

    assert all(lower(t, h) for t in raw)

    # Order by evaluations at a + ratio*b, proportional to -1/time.
    # Verify the entire shelling intersection, including all lower faces.
    others = set(raw) - set(fan)
    for ratio in range(1, len(raw)**2 + 2):
        values = {t: Fraction(interpolate(d, t, a, h)
                              + ratio*interpolate(d, t, b, h), d(*t))
                  for t in others}
        if len(set(values.values())) == len(others):
            break
    else:
        raise AssertionError("No separating direction")
    assert all(x < 0 for x in values.values())
    outer, seen_edges, seen_labels = set(), set(), set()
    order = fan + sorted(others, key=values.get, reverse=True)
    for i, t in enumerate(order):
        faces = set(combinations(t, 3))
        shared = faces & outer
        expected_count = 2 if i >= len(fan) - int(ring) else int(i > 0)
        assert len(shared) == expected_count
        old_edges = {e for f in shared for e in combinations(f, 2)}
        assert set(combinations(t, 2)) & seen_edges == old_edges
        assert set(t) & seen_labels == set().union(*shared)
        if i >= len(fan):
            assert not {a, b} <= set(t)
        seen_edges.update(combinations(t, 2))
        seen_labels.update(t)
        outer ^= faces
    assert outer == hull

    middle = (3, "ab23 ab34 b234", "ab24 a234", "a243b")
    sides = [(2, "ab12 ab23 a123", "ab13 b123", "b132a"),
             (4, "ab34 ab45 a345", "ab35 b345", "b354a")]

    def rim(local):
        boundary_faces = set()
        for t in local:
            boundary_faces ^= set(combinations(t, 3))
        return boundary_faces

    def circuit(s, word):
        ordered = [label(s, char) for char in word]
        return [(-1)**j*d(*ordered[:j], *ordered[j+1:]) for j in range(5)]

    def check_wall(plan):
        # Insert each omitted ray by quotient-linear interpolation.
        wall = h.copy()
        targets = set()
        for s, patterns in enumerate(plan):
            for digit, before, _, _ in patterns:
                i = 6*s + digit
                assert d(a, b, i-1, i+1) > 0
                wall[i] = Fraction(h[i-1]*d(a, b, i, i+1) + h[i+1]*d(a, b, i-1, i),
                                   d(a, b, i-1, i+1))
                assert wall[i] > h[i]
                old = cells(s, before)
                assert not targets.intersection(old)
                targets.update(old)

        def check_parent(t, five=()):
            # Clear denominators on one comparison at a time. Even for
            # large circles at most five denominators are needed per test.
            scale = lcm(*(wall[i].denominator for i in t))
            local = {i: int(wall[i]*scale) for i in t}
            det = d(*t)
            for v in labels:
                if v in t:
                    continue
                h_v = wall[v]
                numerator = (h_v.numerator*scale*det -
                             h_v.denominator*interpolate(d, t, v, local))
                if v in five:
                    assert numerator == 0
                else:
                    assert numerator*det > 0

        for t in set(raw) - targets:
            check_parent(t)

        # Only the fifth point of the same bipyramid is tied. The two
        # signs of its first-order change therefore suffice. All strict
        # tests stay strict under small changes by finiteness.
        for s, patterns in enumerate(plan):
            for digit, before, after, word in patterns:
                coefs = circuit(s, word)
                assert all(coefs[0]*x > 0 for x in coefs[:3])
                assert all(coefs[0]*x < 0 for x in coefs[3:])
                five = cell(s, word)
                assert sum(1 for block, tests in enumerate(plan) for p in tests
                           if 6*block + p[0] in five) == 1
                old, new = cells(s, before), cells(s, after)
                assert rim(old) == rim(new) and len(rim(old)) == 6
                for group, delta in ((old, -1), (new, 1)):
                    direction = [0]*n
                    direction[6*s + digit] = delta
                    for t in group:
                        check_parent(t, five)
                        v, = set(five) - set(t)
                        assert slack_numerator(t, v, direction)*d(*t) > 0

    # A maximal compatible plan chooses the middle flip or both sides
    # in each block. All subsets are obtained by choosing split signs.
    if k <= 3:
        plans = product(([middle], sides), repeat=k)
    else:
        plans = [[pattern]*k for pattern in ([middle], sides)]
        plans.append([sides if s % 2 else [middle] for s in range(k)])
    for plan in plans:
        check_wall(plan)
    _, before, after, _ = middle

    # Compare the complete face-adjacency graph to the displayed block.
    graph = {t: {w for w in raw if adjacent(t, w)} for t in raw}
    for block in blocks:
        local = [(j, j+1) for j in range(5)]
        local += [(6+u, v) for u in range(3) for v in (2*u, 2*u+1)]
        local += [(9, 1), (9, 2), (9, 10), (10, 11), (11, 3), (11, 4)]
        observed = {(i, j) for i, j in combinations(range(12), 2)
                    if block[j] in graph[block[i]]}
        assert observed == {tuple(sorted(e)) for e in local}
    cross = set()
    for s, join in enumerate(joins):
        left, right = blocks[s], blocks[(s+1) % k]
        for u, v in [(left[5], right[0]), (left[8], join), (join, right[6])]:
            cross.add(frozenset((u, v)))
    tag = {t: s for s, block in enumerate(blocks) for t in block}
    assert {frozenset((u, v)) for u in graph for v in graph[u]
            if tag.get(u) != tag.get(v)} == cross
    assert all(len(graph[join]) == 2 for join in joins)

    original_edges = {e for t in raw for e in combinations(t, 2)}

    def check_marked(mesh, selected):
        """Verify the surviving components and the first-flip exclusions."""
        adjacency = {t: {w for w in mesh if adjacent(t, w)} for t in mesh}
        marks = [{cell(s, word)} for s in range(k) for word in ("ab12", "ab45")
                 if cell(s, word) in mesh]
        for s in selected:
            U, V, B0, B1, B2 = cells(s, "ab24 a234 a123 a135 a345")
            T1, T4 = cells(s, "ab12 ab45")
            marks.append({U, V, B0, B1, B2})
            assert adjacency[U] == {T1, T4, V}
            assert adjacency[V] == {U, B0, B2}
            assert adjacency[B0] == {T1, V, B1}
            assert adjacency[B1] == {B0, B2}
            assert adjacency[B2] == {T4, V, B1}
            for word in ("14b2a", "52b4a"):
                # 2*w1 + w4 + 20*b = 3*w2 + 72*a and its reflection.
                v = circuit(s, word)
                assert all(v[0]*x > 0 for x in v[:3])
                assert all(v[0]*x < 0 for x in v[3:])

        for H in marks:
            rest = set(mesh) - H
            contacts = []
            while rest:
                todo = [rest.pop()]
                count = 0
                while todo:
                    neighbors = adjacency[todo.pop()]
                    count += len(neighbors & H)
                    new = neighbors & rest
                    todo.extend(new)
                    rest -= new
                contacts.append(count)
            assert sorted(contacts) == [2, 2]

        for left, right in combinations(marks, 2):
            for t in left:
                for u in adjacency[t] & right:
                    # The two tetrahedra do not make a convex bipyramid
                    # with their common face as equator.
                    face = sorted(set(t) & set(u))
                    labels5 = face + sorted(set(t) ^ set(u))
                    minors = [(-1)**j*d(*labels5[:j], *labels5[j+1:])
                              for j in range(5)]
                    assert not (all(minors[0]*x > 0 for x in minors[:3])
                                and all(minors[0]*x < 0 for x in minors[3:]))
                    for e in combinations(face, 2):
                        # An interior candidate edge is already in four
                        # marked tetrahedra of these two sets.
                        assert e in edges or sum(set(e) <= set(w)
                                                 for w in left | right) >= 4

    def check_side_cycle():
        mesh = set(raw)
        top, bottom = [], []
        for s in range(k):
            for _, old, new, _ in sides:
                mesh.difference_update(cells(s, old))
                mesh.update(cells(s, new))
            top += cells(s, "ab01 ab13 a135 ab35 ab56")
            bottom += cells(s, "b012 b123 b234 b345 b456")
            if s < len(joins):
                bottom.append(joins[s])
        assert len(mesh) == 11*k - 1 and boundary(mesh) == hull
        cycle = top + bottom[::-1]
        assert sorted(cycle) == sorted(mesh)
        assert all(adjacent(t, u) for t, u in zip(cycle, cycle[1:] + cycle[:1]))

    if not ring:
        check_side_cycle()

    def check_compatible():
        choices = [(), (middle,), sides[:1], sides[1:], sides]
        seen = set()
        for plan in product(choices, repeat=k):
            mesh = set(raw)
            removed = set()
            middle_blocks = set()
            for s, patterns in enumerate(plan):
                for digit, old, new, _ in patterns:
                    mesh.difference_update(cells(s, old))
                    mesh.update(cells(s, new))
                    if digit == 3:
                        middle_blocks.add(s)
                    edge = "b3" if digit == 3 else f"a{digit}"
                    removed.add(cell(s, edge))
            assert boundary(mesh) == hull
            mesh_edges = {e for t in mesh for e in combinations(t, 2)}
            assert mesh_edges == original_edges - removed
            if not ring:
                check_marked(mesh, middle_blocks)
            seen.add(frozenset(mesh))
        assert len(seen) == 5**k

    if k <= 2:
        check_compatible()

    def check_route(selected):
        mesh = set(raw)
        for s in selected:
            mesh.difference_update(cells(s, before))
            mesh.update(cells(s, after))
        assert len(mesh) == len(raw) - len(selected)
        assert boundary(mesh) == hull
        if not ring:
            check_marked(mesh, selected)
        changed_edges = {e for t in mesh for e in combinations(t, 2)}
        assert changed_edges == original_edges - {cell(s, "b3") for s in selected}

        paths, path = [], []
        for s in range(k):
            path += cells(s, "b012 ab01 ab12")
            if s in selected:
                path += cells(s, "a123 a135 a345 a234 ab24")
            else:
                path += cells(s, "ab23 b234 ab34")
                paths.append(path)
                path = cells(s, "a123 a135 a345")
            path += cells(s, "ab45 ab56 b456")
            if s < len(joins):
                path.append(joins[s])
        if ring and paths:
            paths[0] = path + paths[0]
        else:
            if ring:
                assert adjacent(path[-1], path[0])
            paths.append(path)
        assert len(paths) == max(1, k-len(selected) + int(not ring))
        assert sorted(t for p in paths for t in p) == sorted(mesh)
        assert all(adjacent(u, v) for p in paths for u, v in zip(p, p[1:]))
        return len(mesh), len(paths)

    if k <= 5:
        selected_sets = [{s for s in range(k) if mask >> s & 1}
                         for mask in range(2**k)]
    else:
        selected_sets = [set(), set(range(k)), set(range(1, k)), set(range(0, k, 2))]
    outcomes = {len(S): check_route(S) for S in selected_sets}
    print("circle" if ring else "chain", k, "vertices", n, "forced", outcomes[0],
          "all middle", outcomes[k], "subsets", len(selected_sets),
          "cycle cells", 12*k if ring else 11*k-1)
    d.cache_clear()


if __name__ == "__main__":
    check_table()
    check_six_points()
    for size in (1, 2, 5):
        check_example(size, False)
    for size in (2, 3, 4, 5, 8, 12, 16):
        check_example(size, True)
