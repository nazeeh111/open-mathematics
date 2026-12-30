"""Exact certificates for Exterior changes around a nonconvex edge star.

Run python3 -B verify.py (Python 3.10 or later, assertions enabled).
Every row (a,b,c,d) stands for the spatial point (a/d,b/d,c/d).
From p=0 its projection has homogeneous plane coordinates (a,b,c).
The fourth coordinate of a lifted plane row encodes 1 + height.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt, lcm


if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

# Quadrilateral in order 0,1,2,3 with one interior vertex 4.
GUARD = "014 124 234 034".split()
ORDER = (1, 4, 3, 2)


def sign(z):
    return (z > 0) - (z < 0)


def area(a, b, c):
    x1, y1, t1 = a[:3]
    x2, y2, t2 = b[:3]
    x3, y3, t3 = c[:3]
    return (x1*(y2*t3-y3*t2) + x2*(y3*t1-y1*t3) + x3*(y1*t2-y2*t1))


def plane(a, b, c):
    def minor(i):
        return area(*(r[:i] + r[i+1:] for r in (a, b, c)))
    return (-minor(0), minor(1), -minor(2), minor(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def vol(vertices, cell):
    a, b, c, d = (vertices[i] for i in cell)
    return dot(plane(a, b, c), d)


def homogeneous(row):
    den = lcm(*(x.denominator for x in row))
    return tuple(int(x*den) for x in row)


def key(*entries):
    return tuple(sorted(entries))


def guard():
    faces = list(map(set, GUARD))

    def valid(path):
        return all(len(faces[a-1] & faces[b-1]) == 2 for a, b in zip(path, path[1:]))

    # Side 23 is on the true outer boundary. The other three sides
    # are incident in order with the star, the d-cell and the neighbor.
    arms = [next(i for i, f in enumerate(faces, 1) if set(side) <= f)
            for side in ("01", "12", "03")]
    assert arms == [1, 2, 4]
    ways = Counter((path[0], path[-1]) for path in permutations(range(1, 5)) if valid(path))
    assert ways[2, 4] == 0 and ways[2, 1] == 1
    assert valid(ORDER)
    print("Routings from the d-cell to the star and neighbor", ways[2, 1], ways[2, 4])


def blend(a, b, x, y):
    return (a*x[0]+b*y[0], a*x[1]+b*y[1])


def front(k):
    delta = Q(1, 100*(k+1)**2)
    anchors = []
    for j in range(k+1):
        y = (2*j-k)*delta
        anchors.append((1-y*y, y))
    rim = []
    for i in range(k):
        a, b = anchors[i:i+2]
        q1 = blend(15, 1, a, b) if 2*i < k else blend(1, 15, a, b)
        q5 = blend(2, Q(1, 16), q1, b)
        q3 = blend(1, 2, q1, q5)
        q2 = blend(1, 3, q1, q3)
        q4 = blend(2, 1, q3, q5)
        rim += [a, q1, q2, q3, q4, q5]
    rim += [anchors[-1], (-1, 0)]
    assert len(rim) == 6*k+2
    return rim


def cloud(k):
    """Return integer homogeneous rows and the triangles of the far disk."""
    prec, tilt, change = 100, 120, 1050
    rim = front(k)
    m = len(rim)
    Qs = list(range(2, m+2))
    Rs = list(range(m+2, 2*m+2))
    # Pole 0 is fixed. Index 1 gives the pole X.
    raw = [None, (0, 0, 1, 1)]
    distance = 4096
    for x, y in rim:
        h = Q(isqrt((x*x+y*y)*(1 << (2*prec)) // 1), 1 << prec)
        raw.append((x, y, 1, 1+h))
    for j, (x, y) in enumerate(rim):
        t = distance / (raw[Qs[j]][3]-1)
        order = (1, 5, 4, 3, 2, 3)[j % 6] if j < 6*k else (j-6*k)+1
        h = distance + Q(order, 1 << tilt) * (t-1)
        raw.append((x*t, y*t, 1, 1+h))
    face = []
    exterior = []
    for j in range(m):
        n = (j+1) % m
        a, b, r, s = Qs[j], Qs[n], Rs[j], Rs[n]
        face.append((1, a, b))
        left = j % 6 in (0, 4) if j < 6*k else j == 6*k
        if not left:
            a, b, r, s = b, a, s, r
        # The annular triangles in this wedge are abr and brs.
        if j < 6*k and j % 6 in (0, 5):
            # Split the diagonal br by a site with a slightly lower height.
            x, y, z, w = ((u+v)/Q(2) for u, v in zip(raw[b], raw[r]))
            center = len(raw)
            raw.append((x, y, z, w-Q(1, 1 << 250)))
            ring = [a, b, s, r, center]
            path = [tuple(ring[int(c)] for c in GUARD[i-1]) for i in ORDER]
        else:
            path = [(a, b, r)]
            path.append((b, r, s))
        if not left:
            path.reverse()
        exterior.append(path)
        face.extend(path)

    rows = []
    for j, row in enumerate(raw):
        if j == 0:
            rows.append((0, 0, 0, 1))
        elif j == 1:
            rows.append(row)
        else:
            u = homogeneous(row)
            rows.append(tuple((x << change) + j**i for i, x in enumerate(u)))
    assert len(rows) == 14*k+6 and len(face) == 22*k+6
    assert all(r[3] > 0 for r in rows) and all(r[2] > 0 for r in rows[1:])
    return rows, Qs, Rs, face, exterior


def geometric_checks(k, vertices, rim, outer, disk):
    """Check every support and all barriers. No floating point is used."""
    n = len(vertices)
    m = len(rim)
    assert len(outer) == m
    assert len(set(key(*t) for t in disk)) == len(disk)
    assert n**6 < 1 << 1050
    # Rows j>=2 reduce modulo 2**1050 to (1,j,j**2,j**3).
    # With pole 1 alone the minor is Vandermonde times (sum(indices)-1).
    assert vertices[:2] == [(0, 0, 0, 1), (0, 0, 1, 1)]
    for j, v in enumerate(vertices[2:], 2):
        assert all(s % (1 << 1050) == j**i for i, s in enumerate(v))
    faces = disk+[(0, outer[i], outer[(i+1) % m]) for i in range(m)]
    assert len(faces) == len({key(*face) for face in faces}) == 2*n-4
    assert set().union(*map(set, faces)) == set(range(n))
    for f in faces:
        form = plane(*(vertices[i] for i in f))
        signs = {sign(dot(form, r)) for j, r in enumerate(vertices) if j not in f}
        assert len(signs) == 1 and 0 not in signs, (f, signs)

    @lru_cache(None)
    def orient(a, b, c):
        return sign(area(vertices[a], vertices[b], vertices[c]))

    def cross(a, b, c, d):
        return orient(a, b, c)*orient(a, b, d) < 0 and orient(c, d, a)*orient(c, d, b) < 0

    def inside(t, v):
        return all(orient(a, b, v) > 0 for a, b in zip(t, t[1:]+t[:1]))

    # Confirm angular order, no additional turns.
    assert all(orient(1, v, rim[(i+1) % m]) > 0 for i, v in enumerate(rim))
    assert sum(orient(1, rim[0], a) > 0 and orient(1, rim[0], b) < 0
               for a, b in zip(rim, rim[1:]+rim[:1])) == 1
    checks = 0
    for j in range(k):
        local = rim[6*j:6*j+7]
        a, b = local[0], local[-1]
        assert all(orient(1, s, t) > 0 for s, t in combinations(local, 2))
        triangles = [tuple(local[int(i)] for i in t)
                     for t in ("016", "156", "135", "123", "345")]
        assert all(orient(*t) == 1 for t in triangles)
        edges = {key(*e) for tri in triangles for e in combinations(tri, 2)}
        # Parent and O have the same sign at every common edge.
        for s, t in ((0, 1), (1, 2), (2, 3), (2, 4)):
            v, w = set(triangles[s]) & set(triangles[t])
            a0, = set(triangles[s]) - {v, w}
            b0, = set(triangles[t]) - {v, w}
            assert orient(v, w, a0) == orient(v, w, 1) == -orient(v, w, b0)
        assert cross(outer[6*j+3], local[1], local[2], local[3])
        # The ten forbidden chords listed in the realization proof.
        missing = {str(u)+str(v) for u, v in combinations(range(7), 2)
                   if key(local[u], local[v]) not in edges}
        crossed = {"03": "12", "04": "12", "05": "12", "14": "23",
                   "25": "34", "36": "45"}
        immediate = {"02": "120", "24": "234", "26": "236", "46": "456"}
        assert missing == set(crossed) | set(immediate)
        for chord, side in crossed.items():
            assert cross(*(local[int(i)] for i in chord+side))
        for triple in immediate.values():
            assert orient(*(local[int(i)] for i in triple)) < 0
        for h in local[1:-1]:
            assert orient(a, b, h) == -1
            for v in range(2, n):
                if v in local:
                    continue
                assert not any(inside(t, v) for t in triangles)
                assert not cross(h, v, a, b), (j, h, v)
                checks += 1
    assert checks == 5*k*(n-9)
    return checks


def boundary(vertices, cells):
    counts = defaultdict(list)
    for t in cells:
        assert len(set(t)) == 4 and t == key(*t)
        orientation = sign(vol(vertices, t))
        assert orientation
        for j in range(4):
            counts[t[:j]+t[j+1:]].append(orientation*(-1)**j)
    assert all(len(z) == 1 or sorted(z) == [-1, 1] for z in counts.values())
    return {t: z[0] for t, z in counts.items() if len(z) == 1}


def flip(vertices, cells, triangle, tips):
    assert len(set(triangle+tips)) == 5
    labels = triangle+tips
    signs = [(-1)**j * sign(vol(vertices, labels[:j]+labels[j+1:])) for j in range(5)]
    assert signs in ([1, 1, 1, -1, -1], [-1, -1, -1, 1, 1])
    old = {key(*triangle, t) for t in tips}
    new = {key(*e, *tips) for e in combinations(triangle, 2)}
    assert old <= cells and not new & cells
    assert boundary(vertices, old) == boundary(vertices, new)
    return cells-old | new


def consecutive(path, close=False):
    end = path[1:]+path[:1] if close else path[1:]
    assert len(path) >= (3 if close else 1)
    assert len(set(path)) == len(path)
    assert all(len(set(t) & set(u)) == 3 for t, u in zip(path, end))


def old_group(rim, outside, start, width):
    # Join both paths at their end sectors.
    inner = [key(0, 1, rim[j], rim[(j+1) % len(rim)]) for j in range(start, start+width)]
    return inner + list(reversed(sum(outside[start:start+width], [])))


def through(rim, outside, outer, region, j, V, change):
    """If change=True spend one exterior loss. Otherwise retain a second cycle."""
    local = rim[6*j:6*j+7]
    labels = [*local, 0, 1, outer[6*j+3]]
    # Local codes 0..6 are rim labels, 7=p, 8=x and 9=R3.

    def at(s):
        return key(*(labels[int(v)] for v in s))

    def row(s):
        return [at(t) for t in s.split()]

    cells = set(region)
    for cut, ends in [("782", "13"), ("784", "35"), ("783", "15"), ("785", "16")]:
        cells = flip(V, cells, at(cut), at(ends))
    ext = sum(outside[6*j:6*j+6], [])
    if change:
        cells = flip(V, cells, at("723"), at("19"))
        cut = ext.index(at("7239"))
        path = (row("0178") + ext[:cut] + row("1279 1239 1238 1358 3458 3457 1357 1379")
                + ext[cut+1:] + row("1567 1568 1678"))
        loop = []
    else:
        path = row("0178") + ext + row("1567 1568 1678")
        loop = row("1237 1357 3457 3458 1358 1238")
    assert len(path) + len(loop) == len(cells) and set(path + loop) == cells
    consecutive(path)
    if loop:
        consecutive(loop, True)
    assert boundary(V, cells) == boundary(V, region)
    return path, loop


def trailing(cycle, end_right):
    """Open the old cycle with its right sector last or its left sector first."""
    if end_right:
        return cycle[6:]+cycle[:6]
    return cycle


def check_cover(cycles, path, use, losses, ext, V, support):
    seen = set()
    for route in cycles + path:
        assert not seen.intersection(route)
        seen.update(route)
    for r in cycles:
        consecutive(r, True)
    for r in path:
        consecutive(r)
    assert bool(cycles) != bool(path)
    assert len(ext-seen) == losses
    assert len(cycles or path) == use
    assert boundary(V, seen) == support


def verify(k):
    assert k >= 2
    vertices, rim, outer, disk, ext = cloud(k)
    count = geometric_checks(k, vertices, rim, outer, disk)
    initial = {key(0, *f) for f in disk}
    support = boundary(vertices, initial)
    exterior = [[key(0, *f) for f in x] for x in ext]
    fixed = set(sum(exterior, []))
    assert len(fixed) == 16*k+4 and fixed == {t for t in initial if 1 not in t}
    assert set(support) == ({key(*f) for f in disk} |
                            {key(0, a, b) for a, b in zip(outer, outer[1:]+outer[:1])})
    assert all(len(sum(exterior[6*i:6*i+6], [])) == 16 for i in range(k))
    # Partition the old pull into cycles, using one for the last two sectors.
    groups = [old_group(rim, exterior, 6*i, 6) for i in range(k)]
    last = old_group(rim, exterior, 6*k, 2)
    assert set(sum(groups, []) + last) == initial
    assert all(1 in group[0] for group in groups+[last])
    check_cover(groups+[last], [], k+1, 0, fixed, vertices, support)
    connectors = []
    changed = []
    loops = []
    for i, group in enumerate(groups):
        bridge, loop = through(rim, exterior, outer, group, i, vertices, False)
        edit, _ = through(rim, exterior, outer, group, i, vertices, True)
        connectors.append(bridge)
        changed.append(edit)
        loops.append(loop)
    # One pair of ordinary sectors gives one traversal from the last
    # protected chain to the first.
    j = 6*k
    free = ([key(0, 1, rim[j], rim[j+1])] + exterior[j] + exterior[j+1]
            + [key(0, 1, rim[j+1], rim[0])])
    assert set(free) == set(last)
    consecutive(free)

    for r in range(k+1):
        tour = sum(changed[:r]+connectors[r:], [])+free
        check_cover([tour]+loops[r:], [], k-r+1, r, fixed, vertices, support)
    for r in range(k-1):
        # Bridge the cyclic gap from block k-1 to block r.
        walk = trailing(groups[-1], True)+free+sum(changed[:r], [])+trailing(groups[r], False)
        paths = [walk]
        i = r+1
        while i < k-1:
            if i+1 == k-1:
                paths.append(groups[i])
            else:
                paths.append(trailing(groups[i], True)+trailing(groups[i+1], False))
            i += 2
        check_cover([], paths, (k-r+1)//2, r, fixed, vertices, support)

    print(k, "blocks,", len(vertices), "sites,", len(initial), "old cells,",
          len(fixed), "exterior,", count, "private-site visibility tests,",
          k+1, "factor and", k-1, "path-cover witnesses", flush=True)


if __name__ == "__main__":
    guard()
    for size in (2, 3, 4, 5, 8):
        verify(size)
