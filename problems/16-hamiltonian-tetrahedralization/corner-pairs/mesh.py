"""From a short assignment to a traversal, with exact pairwise checks.

Faces use a globally consistent orientation. Vertices are numbered
0,...,p-1. The last coordinate triple, at index p, is the stacking
point. All determinants and clipping comparisons use integers.
"""

from collections import Counter
from itertools import combinations, pairwise

from verify_separated import det3, edges


def other(owner, f, a, b):
    """Other triangle at ab, in either orientation."""
    left, right = owner[a, b], owner[b, a]
    assert f in (left, right)
    return right if left == f else left


def assignment_cycle(triangles, info, F, root, assignment):
    """Recover the reduced cycle directly from its unused sides."""
    owner, star, _ = info
    x, y, z = root
    G = other(owner, F, x, z)
    sites = sorted(set(range(len(star))) - {x, y})
    assigned = dict(assignment)
    assert set(root) == set(triangles[F])
    assert sorted(assigned) == list(range(len(triangles)))
    assert assigned[F] == assigned[G] == z
    assert all(v in triangles[f] for f, v in assigned.items())
    assert Counter(assigned.values()) == {v: 2 for v in sites}

    def block(v):
        row = star[v]
        k = len(row)
        a, b = [i for i, f in enumerate(row) if assigned[f] == v]
        if b - a == 1:
            return [row[a], row[b]]
        if b - a == k - 1:
            return [row[b], row[a]]
        # All nonconsecutive pairs tested here have an unambiguous gap.
        assert k >= 5 and b - a in (2, k - 2)
        if b - a != 2:
            a, b = b, a
        return [row[a], row[(a + 1) % k], row[b]]

    previous_count = len(sites) + 1
    while True:
        gaps = {v: row[1] for v in sites if len(row := block(v)) == 3}
        assert len(gaps) < previous_count
        previous_count = len(gaps)
        for v, f in gaps.items():
            w = assigned[f]
            g = gaps.get(w)
            if g is not None and assigned[g] == v:
                assert {v, w} == set(triangles[f]) & set(triangles[g])
                assigned[f], assigned[g] = v, w
                assert len(block(v)) == len(block(w)) == 2
                break
        else:
            break

    skipped = {f: v for v, f in gaps.items()}
    assert len(skipped) == len(gaps)
    blocked = set()
    for v in sites:
        row = block(v)
        for f, g in pairwise(row):
            side = frozenset(triangles[f]) & frozenset(triangles[g])
            assert len(side) == 2 and v in side and side not in blocked
            blocked.add(side)

    def across(f):
        return {
            owner[b, a]
            for a, b in edges(triangles[f])
            if frozenset((a, b)) not in blocked
        }

    first = other(owner, F, x, y)
    last = other(owner, F, y, z)
    assert across(F) == {first, last}
    for f in range(len(triangles)):
        assert len(across(f)) == (0 if f in skipped else 2)
    assert all(set(row) - set(skipped) for row in star)
    prev, f = F, first
    cycle = [F]
    seen = {F}
    while f != F:
        assert f not in seen and f not in skipped
        cycle.append(f)
        seen.add(f)
        assert prev in across(f)
        (g,) = across(f) - {prev}
        prev, f = f, g
    assert cycle[-1] == last and len(cycle) + len(skipped) == len(triangles)
    return cycle, skipped


def support_tests(q, triangles, F, flats):
    """Check all supports, predicted coplanar sites, and stacking."""
    p = len(q) - 1
    for i, face in enumerate(triangles):
        ds = {j: det3(*(q[v] for v in (*face, j))) for j in range(p) if j not in face}
        assert {j for j, d in ds.items() if d == 0} == flats.get(i, set())
        assert min(ds.values()) >= 0 or max(ds.values()) <= 0
        h = det3(*(q[v] for v in (*face, p)))
        assert h * sum(ds.values()) != 0
        assert (h * sum(ds.values()) < 0) == (i == F)


def crossing(q, triangles, f, g):
    """Test the segment of opposite tips against the cone interface."""
    p = len(q) - 1
    a, b = sorted(set(triangles[f]) & set(triangles[g]))
    (c,) = set(triangles[f]) - {a, b}
    (d,) = set(triangles[g]) - {a, b}

    def D(i, j, k, l):
        return det3(q[i], q[j], q[k], q[l])

    assert D(p, a, b, c) * D(p, a, b, d) < 0
    vals = [D(c, d, u, v) for u, v in edges((p, a, b))]
    assert (min(vals) >= 0 or max(vals) <= 0) and vals[0] * vals[2] > 0
    return a, b, c, d, vals[1] != 0


def orders(q, triangles, info, F, root, assignment, repair):
    """Each omitted f at v must have a certified neighbor repair[v, f]."""
    p = len(q) - 1
    cycle, skipped = assignment_cycle(triangles, info, F, root, assignment)
    used = {}
    for f, v in skipped.items():
        g = repair[v, f]
        assert g != F and g not in skipped and g not in used
        assert v in set(triangles[f]) & set(triangles[g])
        used[g] = f
    result = []
    for j, g in enumerate(cycle[1:], 1):
        if g not in used:
            result.append((p, *triangles[g]))
            continue
        prev = cycle[j - 1]
        after = cycle[(j + 1) % len(cycle)]
        a, b, c, d, strict = crossing(q, triangles, used[g], g)
        if a not in triangles[prev]:
            a, b = b, a
        assert {a, d} <= set(triangles[prev]) and {b, d} <= set(triangles[after])
        result.append((p, a, c, d))
        if strict:
            result.append((a, b, c, d))
        result.append((p, b, c, d))
    return result, skipped


def clip_edges(cell, target, planes, common):
    """Check edge intersections with a tetrahedron by interval clipping.

    Each plane records signed affine values on every vertex, nonnegative
    inside the target cell. Compare parameter bounds by cross products.
    A noncommon edge may meet the other cell only at a shared endpoint.
    """
    for a, b in combinations(cell, 2):
        if a in common and b in common:
            continue
        lo, lod = 0, 1
        hi, hid = 1, 1
        for row in planes:
            u, v = row[a], row[b]
            if u < 0 and v < 0:
                break
            if u < 0 and lo * (v - u) < -u * lod:
                lo, lod = -u, v - u
            if v < 0 and hi * (u - v) > u * hid:
                hi, hid = u, u - v
            if lo * hid > hi * lod:
                break
        else:
            assert (hi == 0 and a in common) or (lo == lod and b in common), (
                cell,
                target,
                (a, b),
                (lo, lod),
                (hi, hid),
            )


def check_intersections(q, route):
    """Exact test of every cell pair, including disjoint and coplanar cases."""
    planes = {}
    for face in {tuple(sorted(f)) for cell in route for f in combinations(cell, 3)}:
        a, b, c = (q[v] for v in face)
        planes[face] = [det3(a, b, c, pt) for pt in q]
    inside = {}
    for cell in route:
        inside[cell] = []
        for v in cell:
            row = planes[tuple(sorted(set(cell) - {v}))]
            assert row[v] != 0
            inside[cell].append(row if row[v] > 0 else [-x for x in row])
    for left, right in combinations(route, 2):
        common = set(left) & set(right)
        # A supporting plane may already show that one whole cell meets
        # the other only on the common face, possibly the empty face.
        if any(
            all(row[v] == 0 for v in common)
            and all(row[v] < 0 for v in set(right) - common)
            for row in inside[left]
        ):
            continue
        if any(
            all(row[v] == 0 for v in common)
            and all(row[v] < 0 for v in set(left) - common)
            for row in inside[right]
        ):
            continue
        clip_edges(left, right, inside[right], common)
        clip_edges(right, left, inside[left], common)


def verify(q, triangles, F, root, route):
    p = len(q) - 1
    x, y, z = root

    def volume6(cell):
        return abs(det3(*(q[v] for v in cell)))

    assert {p, x, y} <= set(route[0]) and {p, y, z} <= set(route[-1])
    assert len(set(map(frozenset, route))) == len(route)
    assert set().union(*map(set, route)) == set(range(p + 1))
    assert all(len(set(r) & set(s)) == 3 for r, s in pairwise(route))
    assert all(volume6(cell) > 0 for cell in route)
    assert sum(map(volume6, route)) == sum(
        volume6((p, *face)) for i, face in enumerate(triangles) if i != F
    )
    counts = Counter(frozenset(f) for cell in route for f in combinations(cell, 3))
    assert max(counts.values()) <= 2
    for face, mult in counts.items():
        if mult == 1:
            vals = [det3(*(q[v] for v in face), point) for point in q]
            assert max(vals) == 0 or min(vals) == 0
    check_intersections(q, route)
