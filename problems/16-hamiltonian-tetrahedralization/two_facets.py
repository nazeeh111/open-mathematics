"""Construct the two-facet path and check integer-coordinate examples, Python 3."""
from itertools import combinations


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return (b*z - c*y, c*x - a*z, a*y - b*x)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def facets(points):
    found = set()
    for i, j, k in combinations(range(len(points)), 3):
        n = cross(sub(points[j], points[i]), sub(points[k], points[i]))
        if any(n):
            h = dot(n, points[i])
            heights = [dot(n, p) - h for p in points]
            if max(heights) == 0 or min(heights) == 0:
                found.add(frozenset(v for v, z in enumerate(heights) if z == 0))
    return sorted(found, key=lambda f: tuple(sorted(f)))


def walk_cycle(vertices, adjacent):
    start = min(vertices, key=lambda v: tuple(sorted(v)) if isinstance(v, frozenset) else (v,))
    path = [start]
    while len(path) < len(vertices):
        path.append(next(v for v in vertices if v not in path and adjacent(path[-1], v)))
    assert adjacent(path[-1], start)
    return path


def construct(faces, bottom, top):
    sides = [f for f in faces if f not in (bottom, top)]
    cycle = walk_cycle(sides, lambda f, g: len(f & g) == 2)
    k = next(i for i, s in enumerate(cycle)
             if len(cycle[i-1] & bottom) == 2 and len(s & top) == 2)
    apex, = (cycle[k-1] & bottom) - cycle[k]
    ordered = []
    for i in range(len(cycle)):
        index = (k+i) % len(cycle)
        side = cycle[index]
        if apex in side:
            break
        incoming = side & cycle[index-1]
        outgoing = side & cycle[(index+1) % len(cycle)]
        if len(side) == 3:
            ordered.append(side)
        else:
            # Diagonal from incoming bottom to outgoing top.
            ordered.extend((incoming | (outgoing & top), outgoing | (incoming & bottom)))
    edge = ordered[0] & top
    t, u = sorted(edge)
    rim = walk_cycle(sorted(top), lambda x, y: any({x, y} <= f for f in sides))
    k = rim.index(t)
    rim = rim[k:] + rim[:k]
    if rim[-1] != u:
        rim = rim[:1] + rim[:0:-1]
    fan = [frozenset((t, x, y)) for x, y in zip(rim[1:], rim[2:])]
    return apex, fan + ordered


def check(points, bottom, top):
    faces = facets(points)
    assert bottom in faces and top in faces
    apex, triangles = construct(faces, bottom, top)
    assert len(set(triangles)) == len(triangles)
    tetrahedra = [s | {apex} for s in triangles]
    assert all(len(s & t) == 3 for s, t in zip(tetrahedra, tetrahedra[1:]))
    for s in triangles:
        p, q, r = (points[i] for i in sorted(s))
        assert dot(sub(points[apex], p), cross(sub(q, p), sub(r, p))) != 0
        assert sum(s <= f for f in faces) == 1
    for f in faces:
        if apex in f:
            continue
        ring = walk_cycle(sorted(f), lambda x, y: any(g != f and {x, y} <= g for g in faces))
        polygon = [points[i] for i in ring]
        vectors = [cross(p, q) for p, q in zip(polygon, polygon[1:] + polygon[:1])]
        area = tuple(map(sum, zip(*vectors)))
        component = next(i for i in range(3) if area[i])
        total = 0
        for s in triangles:
            if s <= f:
                p, q, r = (points[i] for i in sorted(s))
                total += abs(cross(sub(q, p), sub(r, p))[component])
        assert total == abs(area[component])
    return len(tetrahedra), sum(len(s) == 4 for s in faces if s not in (bottom, top))


def run():
    square = [(0, 0), (2, 0), (2, 2), (0, 2)]
    arc = [(i, i*i) for i in range(15)]
    examples = [
        ("cube", square, square),
        ("mixed sides", square, [(0, 0), (3, 0), (1, 2)]),
        ("30-vertex prism", arc, arc),
        ("unequal bases", arc, [(-y, x) for x, y in arc[:10]]),
    ]
    for name, base, lid in examples:
        points = [(x, y, 0) for x, y in base] + [(x, y, 1) for x, y in lid]
        bottom = frozenset(range(len(base)))
        top = frozenset(range(len(base), len(points)))
        length, quads = check(points, bottom, top)
        print(f"{name}: {len(points)} vertices, {quads} quadrilateral sides, {length} tetrahedra")


if __name__ == "__main__":
    run()
