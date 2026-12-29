"""Replay two exact cone meshes with polygonal end facets and prescribed turns."""

from itertools import combinations

from check import circuit
from strip import Plan, State, close

M, L = 6, 38
CAP = ((0, 2, 4), (0, 1, 2), (2, 3, 4), (4, 5, 0))


def rim(r, j):
    return 6*r + j % 6


def sides():
    tri = {}
    for s in (0, 1):
        for i, face in enumerate(CAP):
            tri["c", s, i] = tuple(rim(s*L, j) for j in face)
    for r in range(L):
        for j in range(6):
            a, b = rim(r, j), rim(r+1, j)
            tri["w", r, j] = (a, rim(r, j+1), b)
            tri["b", r, j] = (b, rim(r+1, j+1), rim(r, j+1))
    return tri


def vertices():
    scale = 32**L
    ring = [(x*scale, y*scale) for x, y in
            ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))]
    pts = []
    for r in range(L+1):
        pts.extend((x, y, scale-32**(L-r)) for x, y in ring)
        ring = [((x+u)//8, (y+v)//8) for (x, y), (u, v)
                in zip(ring, ring[1:]+ring[:1])]
    return pts


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2])


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def plane(pts, face):
    a, b, c = (pts[j] for j in face)
    return cross(sub(b, a), sub(c, a)), a


def hull(pts, tri):
    """Check all supports and equality sets. Return six times the volume."""
    edges = {}
    vol = 0
    for label, face in tri.items():
        normal, a = plane(pts, face)
        heights = [dot(normal, sub(v, a)) for v in pts]
        assert min(heights) == 0 < max(heights) or min(heights) < 0 == max(heights)
        expected = ({rim(label[1]*L, j) for j in range(6)}
                    if label[0] == "c" else set(face))
        assert {i for i, d in enumerate(heights) if not d} == expected
        vol += abs(sum(heights))
        for i, j in combinations(face, 2):
            key = tuple(sorted((i, j)))
            edges[key] = edges.get(key, 0) + 1
    assert set(edges.values()) == {2}
    assert len(pts) - len(edges) + len(tri) == 2
    assert vol % len(pts) == 0
    return vol//len(pts)


def stack(pts, tri, opening):
    face = tri[opening]
    q = next(x for i, x in enumerate(pts) if i not in face)
    weights = [sum(pts[i][j] for i in face) for j in range(3)]
    scale = 1
    while True:
        p = tuple(scale*t-u for t, u in zip(weights, q))
        factor = 3*scale-1
        signs = {}
        for key, triple in tri.items():
            normal, a = plane(pts, triple)
            internal = next(dot(normal, sub(v, a)) for v in pts
                            if dot(normal, sub(v, a)))
            d = dot(normal, sub(p, tuple(factor*t for t in a)))
            signs[key] = d*internal
        if signs[opening] < 0 and all(z > 0 for f, z in signs.items() if f != opening):
            break
        scale *= 2
        assert scale <= 2**600
    new = [tuple(t*factor for t in x) for x in pts] + [p]
    t = dict(tri)
    del t[opening]
    for j, (a, b) in enumerate(combinations(face, 2)):
        t["p", 0, j] = (len(pts), a, b)
    return new, t


def separate(pts, a, b, apex):
    """Exhibit a separating linear functional on rays from the apex.

    For pairs involving a cap triangle try normals to pairs of rays.
    Their feasible sum has strict signs on every nonshared ray.
    """
    rays = {i: sub(pts[i], pts[apex]) for i in a | b}
    need = (a | b) - (a & b)
    for u, v in combinations(rays.values(), 2):
        normal = cross(u, v)
        vals = {i: dot(normal, r) for i, r in rays.items()}
        if ((min(vals[i] for i in a) >= 0 and max(vals[i] for i in b) <= 0)
                or (max(vals[i] for i in a) <= 0 and min(vals[i] for i in b) >= 0)):
            need = {i for i in need if not vals[i]}
            if not need:
                return
    raise AssertionError((a, b))


def mesh(pts, facets, bases, apex):
    total = hull(pts, facets)
    vol = 0
    faces = {}
    nodes = set()
    for key, base in bases.items():
        tet = (apex,) + base
        assert len(set(tet)) == 4
        nodes.update(tet)
        normal, a = plane(pts, base)
        d = abs(dot(normal, sub(pts[apex], a)))
        assert d
        vol += d
        for tri in combinations(tet, 3):
            faces.setdefault(frozenset(tri), []).append(key)
    assert vol == total and nodes == set(range(len(pts)))
    assert all(1 <= len(v) <= 2 for v in faces.values())
    assert {f for f, v in faces.items() if len(v) == 1} == {
        frozenset(t) for t in facets.values()}
    # Two strict triangular bases have a direct separator given by
    # the difference of their supports normalized at the common apex.
    for u, v in combinations(bases, 2):
        if "c" in (u[0], v[0]):
            separate(pts, set(bases[u]), set(bases[v]), apex)
    adj = {frozenset(v) for v in faces.values() if len(v) == 2}
    print(f"{len(pts)} vertices, {len(bases)} positive cells, {len(adj)} dual edges")
    return adj, faces


def cap(omitted, flip=False):
    """Keep two spokes of the triangle tree. Its leaves are the three ears."""
    links = [(0, t+1) for t in range(3) if t != omitted]
    ports = {}
    for t in range(3):
        if t == omitted:
            ports[2*t] = ports[2*t+1] = t+1
        else:
            ports[2*t+int(flip)] = t+1
    x = tuple(sorted(ports))
    p = tuple(next(j for j, b in enumerate(x)
                   if a != b and (ports[a] == omitted+1) == (ports[b] == omitted+1))
              for a in x)
    return State(x, p), (links, ports)


def walk(tri, order, cut, apex, info):
    adj, faces = info
    starts = [i for i, t in enumerate(order) if t not in cut and order[i-1] in cut]
    assert len(starts) == 1
    i, = starts
    path = (order[i:]+order[:i])[:-len(cut)]
    assert set(path) == set(tri)-cut
    assert all(frozenset((a, b)) in adj for a, b in zip(path, path[1:]))
    for j, neighbor in ((0, order[i-1]), (-1, order[(i+len(path)) % len(order)])):
        contact = (set(tri[path[j]]) & set(tri[neighbor])) | {apex}
        assert len(contact) == 3
        assert faces[frozenset(contact)] == [path[j]]
    return path


def try_opening(pts, tri):
    opening = ("w", 0, 0)
    new, boundary = stack(pts, tri, opening)
    bases = {u: t for u, t in tri.items() if u != opening}
    info = mesh(new, boundary, bases, len(pts))
    end, cap2 = cap(2)
    pairs = set()
    for active, bit in [(True, 0), (True, 1), (False, 0)]:
        start, cap1 = cap(0) if active else cap(1, flip=True)
        a = Plan(M, start)
        a.uniform(bit)
        trace = a.trace + close(M, a.s, end, L-1)
        order = circuit(M, start, end, trace, (cap1, cap2), (CAP, CAP))
        path = walk(tri, order, {opening}, len(pts), info)
        pairs.add(frozenset((path[0], path[-1])))
    assert len(pairs) == 3
    print("All three pairs of lateral facets on one cone mesh")


def place(a, goal, length):
    """Move the active positions to a specified set at a specified time."""
    target = State(tuple(sorted(goal)), a.s.p)
    a.align(target.gaps(M))
    z = (a.s.x[0]-target.x[0]) % M
    a.uniform(0, z)
    a.uniform(1, length-len(a.trace))
    assert {t % M for t in a.s.x} == set(goal)


def try_ring(pts, tri):
    r = L//2
    v = rim(r, 0)
    cut = {u for u, face in tri.items() if v in face}
    assert len(cut) == 6
    bases = {u: t for u, t in tri.items() if u not in cut}
    info = mesh(pts, tri, bases, v)
    start, cap1 = cap(0)
    end, cap2 = cap(1)
    missing = set()
    for mode in range(6):
        a = Plan(M, start)
        if mode < 2:
            place(a, (1, 2, 3, 5), r-1)
            i = next(i for i, y in enumerate(a.s.x) if y % M == 5)
            j = next(j for j in range(4) if j != i and a.s.p[j] != (j+1) % 4)
            a.add(tuple(int(0 < (t-j) % 4 <= (i-j) % 4) for t in range(4)))
            a.uniform(mode)
        elif mode < 4:
            # Start from the opposite cap and reflect j -> -j.
            # The old site j=0 becomes site 1 under reversal.
            from strip import reverse_trace
            a = Plan(M, end.reverse(M))
            place(a, (0, 2, 3, 4), r-1)
            i = next(i for i, y in enumerate(a.s.x) if y % M == 0)
            j = next(j for j in range(4) if j != i and a.s.p[j] != (j+1) % 4)
            a.add(tuple(int(0 < (t-j) % 4 <= (i-j) % 4) for t in range(4)))
            a.uniform(mode-2)
        else:
            lower = mode-4
            place(a, (1, 2, 3, 5), r-1)
            a.uniform(lower)
            a.uniform(1-lower)
        if 2 <= mode < 4:
            trace = reverse_trace(M, a.trace + close(M, a.s, start.reverse(M), r-1))
        else:
            trace = a.trace + close(M, a.s, end, r-1)
        order = circuit(M, start, end, trace, (cap1, cap2), (CAP, CAP))
        walk(tri, order, cut, v, info)
        links = {frozenset((t, order[j-1])) for j, t in enumerate(order)}
        absent = [frozenset((t, u)) for t, u in combinations(cut, 2)
                  if len(set(tri[t]) & set(tri[u])) == 2
                  and frozenset((t, u)) not in links]
        assert len(absent) == 1
        missing.update(absent)
    assert len(missing) == 6
    print("All six choices of the missing edge of the star")


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    points, triangles = vertices(), sides()
    try_opening(points, triangles)
    try_ring(points, triangles)
