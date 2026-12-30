"""Verify the disk examples and the sharp constructions by whole-cell traces.

Standard Python 3.10+. All geometry uses integer coordinates and determinants.
No output files, downloaded data, solver, or precomputed list of paths.
"""
from collections import Counter
from itertools import combinations

EXAMPLES = {
    19: ("012 123 314 315 316 145", "13 14 15", {"01", "12"}),
    27: ("012 203 324 435 546 467 468 469 748", "23 46 47 48", {"12"}),
    45: ("012 203 034 035 036 356 324 249 92a a9b bac acd ace acf dae",
         "03 35 36 29 ac ad ae", set()),
}

def code(items):
    return tuple(sorted(items))

def words(group):
    return [code(int(c, 36) for c in w) for w in group.split()]

def only(items):
    v, = items
    return v

def edits(n):
    parents, edges, _ = EXAMPLES[n]
    return list(enumerate(words(parents) + words(edges), 3))

def disk(n, skip=None):
    triangles = {(0, 1, 2)}
    old = None
    for x, base in edits(n):
        if x == skip:
            continue
        before = {f for f in triangles if set(base) <= set(f)}
        if len(base) == 3:
            assert before == {base}
        else:
            if old is None:
                old = triangles.copy()
            assert len(before) == 2 and before <= old
        edges = Counter(e for t in before for e in combinations(t, 2))
        triangles -= before
        triangles.update(code((*e, x)) for e, c in edges.items() if c == 1)
    return sorted(triangles)

def owner(cells, face):
    return only(t for t in cells if set(face) <= set(t))

def contact(cells, j):
    return owner(cells, (j, (j + 1) % 3))

def adjacent(t, u):
    return len(set(t) & set(u)) == len(t) - 1

def trace(cells, left, right=None):
    """Exhaustive simple paths, pruning only by necessary conditions."""
    n = len(cells)
    items = [set(t) for t in cells]
    adj = [sum(1 << j for j, u in enumerate(items) if len(t & u) == len(t) - 1)
           for t in items]
    target = None if right is None else cells.index(right)
    indices = [cells.index(left)]

    def search(v, rest):
        if rest == 0:
            return target is None or target == v
        if v == target:
            return False
        candidates = adj[v] & rest
        fringe = candidates & -candidates
        seen = 0
        while fringe:
            k = fringe & -fringe
            seen |= k
            fringe = (adj[k.bit_length() - 1] | fringe) & rest & ~seen
        if seen != rest:
            return False
        if target is not None:
            for j, a in enumerate(adj):
                if rest >> j & 1 and j != target and (a & (rest | (1 << v))).bit_count() < 2:
                    return False
        while candidates:
            k = candidates & -candidates
            indices.append(k.bit_length() - 1)
            if search(indices[-1], rest ^ k):
                return True
            indices.pop()
            candidates ^= k
        return False

    if search(indices[0], ((1 << n) - 1) ^ (1 << indices[0])):
        order = [cells[i] for i in indices]
        assert len(order) == len(set(order)) == n
        assert all(adjacent(t, u) for t, u in zip(order, order[1:]))
        return order
    return None

def turns(cells):
    return {str(i) + str(j) for i, j in combinations(range(3), 2)
            if trace(cells, contact(cells, i), contact(cells, j))}

def verify_disks():
    for n, (_, _, expected) in EXAMPLES.items():
        faces = disk(n)
        assert len(faces) == n and turns(faces) == expected
        print("D" + str(n), "turns", sorted(expected))
    full = disk(45)
    assert all(trace(full, contact(full, i)) for i in range(3))
    assert turns(disk(45, skip=21)) == turns([t for t in full if 23 not in t]) == {
        "01", "02", "12"}
    deg = Counter(x for f in full for x in f)
    assert [deg[i] for i in range(3)] == [6, 3, 6]
    assert min(deg[i] for i in range(3, 25)) >= 4
    assert max(deg.values()) <= 10
    print("D45 has three free-end paths and both modified disks have all turns")

def sub(a, b):
    return tuple(i - j for i, j in zip(a, b))

def dot(a, b):
    return sum(i * j for i, j in zip(a, b))

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

class Hull:
    """Maintain a triangulated boundary and check every supporting plane."""
    def __init__(self):
        h = 1 << 240
        self.points = {0: (0, 0, 0), 1: (h, 0, 0), 2: (0, h, 0), 3: (0, 0, h)}
        self.inside = (h // 4,) * 3
        self.faces = set(combinations(range(4), 3))
        self.planes = {f: self.plane(f) for f in self.faces}
        self.quads = []

    def plane(self, triangle):
        x, y, z = (self.points[v] for v in triangle)
        n = cross(sub(y, x), sub(z, x))
        sign = dot(n, sub(self.inside, x))
        assert sign
        if sign > 0:
            n = tuple(-v for v in n)
        return n, dot(n, x)

    def insert(self, i, base, *, snap=False, flat=None):
        """Beyond the face(s) at base. A flat step ties the specified neighbor."""
        assert i not in self.points
        visible = {f for f in self.faces if set(base) <= set(f)}
        assert len(visible) == 4 - len(base)
        if flat is None:
            support = None
            v, center = self.inside, base
        else:
            support = code(flat)
            assert support in self.faces and support not in visible
            center = set(base) & set(flat)
            assert len(center) == 2
            v = self.points[only(set(flat) - center)]
        g = 1 << 100 if snap else 1
        total = [sum(self.points[a][k] for a in center) for k in range(3)]
        m = len(center)
        previous = False
        for j in range(1, 130):
            s = 1 << j
            p = tuple(((s + 1) * a - m * b) // (s * m * g) * g
                      for a, b in zip(total, v))
            diff = {f: dot(n, p) - c for f, (n, c) in self.planes.items()}
            if all(z > 0 if f in visible else z == 0 if f == support else z < 0
                   for f, z in diff.items()):
                if previous:
                    break
                previous = True
        else:
            raise AssertionError(("the fixed grid was too coarse", i, base))
        self.points[i] = p
        if support:
            self.quads.append(frozenset((*support, i)))
        border = Counter(e for f in visible for e in combinations(f, 2))
        for f in visible:
            self.faces.remove(f)
            del self.planes[f]
        for e, c in border.items():
            if c == 1:
                f = code((*e, i))
                assert f not in self.faces
                self.faces.add(f)
                self.planes[f] = self.plane(f)

    def check(self):
        assert len(self.faces) == 2 * len(self.points) - 4
        edges = Counter(e for f in self.faces for e in combinations(f, 2))
        assert set(edges.values()) == {2}
        for f, (n, c) in self.planes.items():
            expected = next((q for q in self.quads if set(f) <= q), frozenset(f))
            signs = {i: dot(n, v) - c for i, v in self.points.items()}
            assert max(signs.values()) == 0
            assert frozenset(i for i, s in signs.items() if not s) == expected

    def volume(self, cell):
        a, b, c, d = (self.points[i] for i in cell)
        return abs(dot(cross(sub(b, a), sub(c, a)), sub(d, a)))

    def check_mesh(self, cells):
        assert len(cells) == len(set(cells))
        assert set().union(*cells) == self.points.keys()
        assert all(self.volume(t) > 0 for t in cells)
        facets = Counter(f for t in cells for f in combinations(t, 3))
        assert max(facets.values()) <= 2
        assert {f for f, c in facets.items() if c == 1} == self.faces
        rhs = sum(c - dot(n, self.inside) for n, c in self.planes.values())
        assert sum(map(self.volume, cells)) == rhs
        return {f for f, c in facets.items() if c == 2}

def translated(triangle, labels):
    return code(labels[i] for i in triangle)

def cone(p, faces):
    return [code((*t, p)) for t in faces]

def replacement(hull, p, labels, start, end, omit):
    """Lift a path from the suppressed pair through the actual four sectors."""
    reduced = disk(45, skip=21)
    path = trace(reduced, contact(reduced, start), contact(reduced, end))
    assert path
    group = [i for i, t in enumerate(path) if {2, 9} <= set(t)]
    assert len(group) == 2 and group[1] == group[0] + 1
    i, j = group
    inside = [t for t in disk(45) if 21 in t]
    cells = cone(p, [translated(t, labels) for t in inside])
    assert len(cells) == 4
    left = path[i - 1] if i else (start, (start + 1) % 3)
    right = path[j + 1] if j + 1 < len(path) else (end, (end + 1) % 3)
    def port(x, y):
        return code((*translated(set(x) & set(y), labels), p))
    entrance, exit_face = port(path[i], left), port(path[j], right)
    prefix = cone(p, [translated(t, labels) for t in path[:i]])
    suffix = cone(p, [translated(t, labels) for t in path[j + 1:]])
    for a, b in combinations(cells, 2):
        if not adjacent(a, b):
            continue
        if omit:
            target = [t for t in cells if t != a]
            if not any(set(entrance) <= set(t) for t in target):
                continue
            if not any(set(exit_face) <= set(t) for t in target):
                continue
        else:
            common = set(a) & set(b)
            apex_pair = set(a) ^ set(b)
            new = [code((*apex_pair, *e)) for e in combinations(common, 2)]
            # Positive subvolumes summing to the bipyramid volume
            # certify the strict piercing of the common triangle.
            if min(map(hull.volume, new)) == 0:
                continue
            if sum(map(hull.volume, new)) != hull.volume(a) + hull.volume(b):
                continue
            target = [t for t in cells if t not in (a, b)] + new
        order = trace(target, owner(target, entrance), owner(target, exit_face))
        if order:
            return prefix + order + suffix
    raise AssertionError("no lifting of the suppressed turn")

def assembled(hull, p, paths, r, d, omitted=False):
    pull = set(cone(p, [f for f in hull.faces if p not in f]))
    original = hull.check_mesh(pull)
    assert len(paths) == max(1, r)
    for path in paths:
        assert path and all(adjacent(t, u) for t, u in zip(path, path[1:]))
    if r == 0:
        assert adjacent(paths[0][0], paths[0][-1])
    cells = [t for path in paths for t in path]
    assert len(cells) == len(set(cells))
    if omitted:
        assert set(cells) <= pull and len(pull) - len(cells) == d
    else:
        walls = hull.check_mesh(cells)
        assert len(pull - set(cells)) == 2*d
        assert len(original - walls) == sum(p not in t for t in cells) == d

def verify_marked():
    hull = Hull()
    for i, base in edits(45)[1:]:
        hull.insert(i, base)
    hull.check()
    assert hull.faces == set(disk(45)) | {(0, 1, 2)}
    p = 25
    hull.insert(p, (0, 1, 2))
    hull.check()
    for a, b in combinations(range(3), 2):
        order = replacement(hull, p, range(25), a, b, False)
        assert set((p, a, (a + 1) % 3)) <= set(order[0])
        assert set((p, b, (b + 1) % 3)) <= set(order[-1])
        assembled(hull, p, [order], 1, 1)
    print("26-vertex marked polytope, all three turns by one strict flip each")

ARMS = dict(N="YAB", M="ZYA", L="ZXA", O="YBX", P="XBC", Q="XCA", D="ZXY")
ROUTES = {(0, 2): "NMLDOPQ", (0, 1): "NODMLQP", (1, 2): "PONMDLQ",
          (0, None): "NMLQPOD", (1, None): "PQLMNOD", (2, None): "QPONMLD"}

def chain(hull, labels, p, j, a, b, omit):
    macro, sites = labels[j]
    def side(i):
        if i is None:
            return None
        v = set(macro[:3]) & set(labels[i][0][:3])
        return only(k for k in range(3) if v == {macro[k], macro[(k + 1) % 3]})
    entry, exit_side = side(a), side(b)
    if (entry, exit_side) not in ROUTES:
        return chain(hull, labels, p, j, b, a, omit)[::-1]
    route = ROUTES[entry, exit_side]
    assert set(route) == set(ARMS) and len(route) == 7
    def arm(letter):
        return code(macro["ABCXYZ".index(k)] for k in ARMS[letter])
    def door(letter):
        e = set(arm(letter)) & set(arm("D"))
        return only(i for i in range(3) if e == {sites[i], sites[(i + 1) % 3]})
    k = route.index("D")
    x = door(route[k - 1])
    y = None if k + 1 == len(route) else door(route[k + 1])
    if j and y is not None:
        middle = replacement(hull, p, sites, x, y, omit)
    else:
        region = [t for t in disk(45) if j or 23 not in t]
        seq = trace(region, contact(region, x), contact(region, y) if y is not None else None)
        assert seq
        middle = cone(p, [translated(t, sites) for t in seq])
    return (cone(p, list(map(arm, route[:k]))) + middle +
            cone(p, list(map(arm, route[k + 1:]))))

def verify_family(flat_count):
    hull = Hull()
    labels = []
    for j, (a, b, c) in enumerate(sorted(hull.faces)):
        x = 4 + 25*j
        y, z = x + 1, x + 2
        hull.insert(x, (a, b, c), snap=True)
        hull.insert(y, (x, a, b))
        hull.insert(z, (y, x, a), flat=(x, a, c) if j < flat_count else None)
        sites = [z, x, y] + [x + i for i in range(3, 25)]
        for i, base in edits(45):
            hull.insert(sites[i], translated(base, sites))
        labels.append(((a, b, c, x, y, z), sites))
    assert len(hull.points) == 104 and len(hull.quads) == flat_count
    hull.check()
    p = labels[0][1][23]
    for r in range(3):
        d = max(0, 3 - 2*r)
        for omit in (False, True):
            cuts = {2*i+1 for i in range(r)}
            sections = [chain(hull, labels, p, j,
                              None if (j - 1) % 4 in cuts else (j - 1) % 4,
                              None if j in cuts else (j + 1) % 4, omit)
                        for j in range(4)]
            paths = [[]]
            first = (max(cuts) + 1) % 4 if r else 0
            for i in range(4):
                j = (first + i) % 4
                paths[-1].extend(sections[j])
                if j in cuts and i < 3:
                    paths.append([])
            assembled(hull, p, paths, r, d, omit)
    print("104 vertices,", flat_count, "quadrilaterals, all three costs d = 3, 1, 0")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    verify_disks()
    verify_marked()
    for flat in range(5):
        verify_family(flat)
