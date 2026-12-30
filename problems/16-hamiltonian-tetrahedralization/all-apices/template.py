"""The local construction, adapted from the exact companion for
Forced loss of blocked walls in Hamiltonian tetrahedralizations.
Source at revision f7f51d695e16b83265fdf505f4d5413c1ea5454a
problems/16-hamiltonian-tetrahedralization/blocked-walls/check.py.
The new annuli, moving-apex orders and global construction are separate.

Core data: B. D. McKay, Plane graphs, nonham44m4.pc, record 548
(one-based), https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Plane dual, renumbered from zero as in "Blocked triangles in projections of convex three-polytopes and prescribed paths through tetrahedra".
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Enable assertions, do not use -O.")


def simplex(*vertices):
    return tuple(sorted(vertices))


def subfaces(face):
    return combinations(face, len(face) - 1)


def incidence(faces):
    result = defaultdict(list)
    for face in faces:
        for side in subfaces(face):
            result[side].append(face)
    return result


def common(a, b):
    return simplex(*(set(a) & set(b)))


def other(a, b):
    v, = set(a) - set(b)
    return v


def cycle_edges(face):
    for i in range(len(face)):
        yield face[i], face[(i + 1) % len(face)]


CORE = """
0 1 2   0 1 3   1 2 4   0 2 5
0 3 6   1 3 7   1 4 7   2 4 8
2 5 8   0 5 6   3 6 9   3 7 9
4 7 10   4 8 10   5 8 11   5 6 11
6 9 11   7 9 12   7 10 13   8 10 14
8 11 12   9 11 12   7 12 15   7 13 16
10 13 14   8 14 17   8 12 15   7 15 18
7 16 19   13 16 20   13 14 20   14 17 21
8 15 17   15 17 18   7 18 19   16 19 22
16 20 22   14 20 21   17 21 23   17 18 23
18 19 23   19 22 23   20 21 22   21 22 23
"""
numbers = list(map(int, CORE.split()))
T = [tuple(numbers[i:i + 3]) for i in range(0, len(numbers), 3)]
G = [[j for j, u in enumerate(T) if len(common(t, u)) == 2] for t in T]
P = (11, 5, 1, 10, 16, 15, 14, 8, 7, 13, 17, 19, 22, 24, 27, 30, 29, 33, 36, 35, 39, 38)
U = sorted(set(range(44)) - set(P))
OPEN = 11
BASE = (3, 7, 9)
ROUTES = {
    5: [11, 17, 22, 27, 33, 39, 40, 34, 28, 35, 36, 29, 23, 18, 12, 13,
        19, 24, 30, 37, 42, 43, 38, 31, 25, 32, 26, 20, 21, 16, 15, 14,
        8, 7, 2, 6, 5, 1, 0, 3, 9, 4, 10],
    10: [11, 17, 22, 27, 33, 39, 40, 34, 28, 35, 36, 29, 23, 18, 12, 13,
         19, 24, 30, 37, 42, 43, 38, 31, 25, 32, 26, 20, 21, 16, 10, 4,
         1, 0, 3, 9, 15, 14, 8, 7, 2, 6, 5],
    17: [11, 10, 16, 21, 17, 22, 27, 33, 39, 40, 34, 28, 35, 36, 29, 23,
         18, 12, 13, 19, 24, 30, 37, 42, 43, 38, 31, 25, 32, 26, 20, 14,
         15, 9, 4, 1, 0, 3, 8, 7, 2, 6, 5],
}
OMIT = {
    5: [11, 17, 22, 26, 32, 25, 31, 37, 30, 29, 36, 42, 43, 38, 39, 33, 27,
        34, 40, 41, 35, 28, 23, 18, 24, 19, 13, 12, 6, 5, 1, 4, 9, 3, 0, 2,
        7, 8, 14, 20, 21, 16, 10],
    10: [11, 17, 22, 26, 32, 25, 31, 37, 30, 29, 36, 42, 43, 38, 39, 33, 27,
         34, 40, 41, 35, 28, 23, 18, 24, 19, 13, 12, 6, 2, 7, 8, 14, 20, 21,
         16, 10, 4, 9, 3, 0, 1, 5],
    17: [11, 5, 1, 4, 9, 3, 0, 2, 6, 12, 18, 24, 19, 13, 7, 8, 14, 20, 26,
         32, 25, 31, 38, 43, 41, 35, 36, 42, 37, 30, 29, 23, 28, 34, 40, 39,
         33, 27, 22, 17, 21, 16, 10],
}
END_ROUTES = {
    5: [5, 6, 12, 13, 19, 24, 18, 23, 28, 34, 27, 33, 39, 40, 41, 35, 36,
        29, 30, 37, 42, 43, 38, 31, 25, 32, 26, 22, 17, 21, 20, 14, 8, 7,
        2, 0, 3, 9, 15, 16, 10, 4, 1],
    17: [17, 21, 16, 10, 4, 9, 15, 14, 20, 26, 22, 27, 33, 32, 25, 19, 24,
         30, 29, 36, 35, 41, 43, 42, 37, 31, 38, 39, 40, 34, 28, 23, 18,
         12, 13, 7, 8, 3, 0, 2, 6, 5, 1],
}


def census(deleted=None):
    """Classify the complements of all perfect matchings, without symmetry reduction."""
    counts = Counter()
    excluded = set()

    def visit(left):
        if left:
            a = min(left, key=lambda x: (len(set(G[x]) & left), x))
            for b in G[a]:
                if b in left:
                    edge = simplex(a, b)
                    excluded.add(edge)
                    visit(left - {a, b})
                    excluded.remove(edge)
            return
        unseen = set(range(44)) - {deleted}
        parts = 0
        while unseen:
            stack = [unseen.pop()]
            parts += 1
            while stack:
                i = stack.pop()
                for j in G[i]:
                    if j in unseen and simplex(i, j) not in excluded:
                        stack.append(j)
                        unseen.remove(j)
        counts[parts] += 1
    if deleted is None:
        visit(set(range(44)))
        assert counts == {2: 674, 3: 56, 4: 203, 5: 2, 6: 4}
    else:
        visit(set(range(44)) - {deleted} - set(G[deleted]))
        assert counts == {2: 8, 3: 138, 4: 7, 5: 10}
    label = "G" if deleted is None else f"G-{deleted}"
    print(label, "matching complements", dict(sorted(counts.items())))


def old_checks():
    assert len(set(T)) == len(T) == 44 and T[OPEN] == BASE
    assert all(len(n) == 3 for n in G)
    assert len(incidence(T)) == 66 and all(len(a) == 2 for a in incidence(T).values())
    assert Counter(len(set(G[j]) & set(U)) for j in U) == {1: 2, 2: 20}
    assert set(G[OPEN]) <= set(P)
    for j, route in ROUTES.items():
        assert sorted(route + [41]) == list(range(44))
        assert all(b in G[a] for a, b in cycle_edges(route))
        assert set(G[OPEN]) - {route[1], route[-1]} == {j}
        i = route.index(40)
        assert {route[i - 1], route[i + 1]} == {34, 39}
    for j, route in OMIT.items():
        assert sorted(route + [15]) == list(range(44))
        assert all(b in G[a] for a, b in cycle_edges(route))
        assert set(G[OPEN]) - {route[1], route[-1]} == {j}
    for x, order in END_ROUTES.items():
        assert order[0] == x and order[-1] == 1
        assert sorted(order + [OPEN]) == list(range(44))
        assert all(b in G[a] for a, b in zip(order, order[1:]))
    census()
    census(17)


# Homogeneous plane points (X,Y,D) stand for (X/D,Y/D), with D > 0.
def bary(pts, w):
    assert len(pts) == len(w) and all(t >= 0 for t in w) and sum(w)
    base = lcm(*(u[2] for u in pts))
    factors = [v * (base // u[2]) for u, v in zip(pts, w)]
    xyz = tuple(sum(v * u[i] for u, v in zip(pts, factors)) for i in range(3))
    g = gcd(*xyz)
    return tuple(v // g for v in xyz)


def det(a, b, c):
    x, y, z = a
    m, n, r = b
    u, v, w = c
    return (x * (n * w - r * v) + y * (r * u - m * w)
            + z * (m * v - n * u))


def inside(pos, v, triple):
    signs = [det(pos[a], pos[b], pos[v]) for a, b in cycle_edges(triple)]
    return min(signs) > 0 or max(signs) < 0


def crosses(pos, a, b, c, d):
    def opposite(i, j, k, m):
        return det(pos[i], pos[j], pos[k]) * det(pos[i], pos[j], pos[m]) < 0
    return opposite(a, b, c, d) and opposite(c, d, a, b)


def normalized_map(scale):
    """Move a weak triangular drawing's branch sites off their three supporting lines."""
    rim = dict(zip(BASE, [(0, 0, 1), (1, 0, 1), (0, 1, 1)]))
    flat, parents, depth, branch = dict(rim), {}, {OPEN: 0}, {}
    used = {OPEN}
    for j in P[1:]:
        prev, = used & set(G[j])
        used.add(j)
        x = other(T[j], T[prev])
        assert x not in flat
        a, b = parents[x] = common(T[j], T[prev])
        depth[j] = depth[prev] + 1
        branch[j] = other(BASE, (a, b)) if prev == OPEN else branch[prev]
        flat[x] = bary([flat[a], flat[b]], [1, 1])
    assert set(flat) == set(range(24))
    pos = dict(rim)
    for j, x in zip(P[1:], parents):
        t = scale ** (1 + max(depth.values()) - depth[j])
        pos[x] = bary([flat[x], rim[branch[j]]], [t - 1, 1])
    return pos, parents, max(depth.values())


# The two little disks, local labels only.
D = '016 025 035 036 125 145 146 345 346'.split()
H = D + ['017', '027']
D_COORD = {3: (5, 7), 4: (7, 11), 5: (1, 22), 6: (12, 2)}
D_PARENTS = {5: (0, 2), 6: (0, 1), 3: (0, 6), 4: (3, 5)}
PATHS = {
    '01 02': '016 036 035 345 346 146 145 125 025',
    '01 12': '016 036 346 146 145 345 035 025 125',
    '02 12': '025 035 345 346 036 016 146 145 125',
    '17 27': '017 016 036 035 345 346 146 145 125 025 027',
    '17 12': '017 027 025 035 345 346 036 016 146 145 125',
    '27 12': '027 017 016 036 346 146 145 345 035 025 125',
}


def cone(face):
    return simplex(-1, *face)


class Patch:
    def __init__(self, disk, sides, kind, r):
        self.ids = ids = dict(sides)
        if kind == 'H':
            ids[0] = disk.add([ids[i] for i in (1, 2, 7)],
                              (r**4 - r**3 - 1, 1, r**3), (ids[1], ids[7]))
            scale = (r*r, r*r, 1)
        elif kind == 'special':
            scale = (r, r*r, 1)
        else:
            assert kind == 'D'
            scale = (r, 1, 1)
        for i, (a, b) in D_PARENTS.items():
            x, y = D_COORD[i]
            weights = [t * v for t, v in zip(scale, (26-x-y, x, y))]
            ids[i] = disk.add([ids[0], ids[1], ids[2]], weights, (ids[a], ids[b]))
        self.triangles = {self.face(f) for f in (H if kind == 'H' else D)}
        disk.faces.update(self.triangles)

    def face(self, label):
        return simplex(*(self.ids[int(i)] for i in label))

    def route(self, entry, exit_):
        for pair, sequence in PATHS.items():
            if not set(''.join(pair.split())) <= set(map(str, self.ids)):
                continue
            u, v = [self.face(label) for label in pair.split()]
            if {u, v} == {entry, exit_}:
                result = [self.face(label) for label in sequence.split()]
                assert set(result) == self.triangles
                return [cone(t) for t in (result if entry == u else reversed(result))]
        raise AssertionError((entry, exit_))


class Disk:
    def __init__(self):
        self.pos = [(0, 0, 1), (1, 0, 1), (0, 1, 1)]
        self.parents = {}
        self.faces = set()
        self.modules = []

    def add(self, sites, weights, parents):
        v = len(self.pos)
        a, b = parents
        assert 0 <= a < v and 0 <= b < v and a != b
        self.parents[v] = simplex(a, b)
        self.pos.append(bary([self.pos[j] for j in sites], weights))
        return v


def one_sided(disk, u, v, opposite, r):
    if u in disk.parents.get(opposite, ()):
        u, v = v, u
    assert u not in disk.parents.get(opposite, ())
    return Patch(disk, {1: u, 2: opposite, 7: v}, 'H', r)


class Template:
    def __init__(self, disk, rim, scale, r):
        self.disk, self.rim = disk, rim
        self.start = len(disk.pos)
        q, parents, h = normalized_map(scale)
        self.h = h
        ids = dict(zip(BASE, rim))
        for i, (a, b) in parents.items():
            x, y, d = q[i]
            ids[i] = disk.add(rim, (d-x-y, x, y), (ids[a], ids[b]))
        self.t = [simplex(*(ids[i] for i in tri)) for tri in T]
        self.patches = {}
        for j in P[1:]:
            disk.faces.add(self.t[j])
        for j in U:
            free = [common(self.t[j], self.t[i]) for i in G[j] if i in U]
            if len(free) == 1:
                a, b = free[0]
                patch = one_sided(disk, a, b, other(self.t[j], free[0]), r)
            else:
                assert len(free) == 2
                u, = common(*free)
                rest = sorted(set(self.t[j]) - {u})
                v, w = rest
                if j in (40, 41):
                    I = (19, 18, 23) if j == 40 else (23, 19, 22)
                    assert u == ids[I[0]]
                    v, w = ids[I[1]], ids[I[2]]
                patch = Patch(disk, {0: u, 1: v, 2: w},
                              'special' if j == 41 else 'D', r)
            self.patches[j] = patch
        assert len(disk.pos) - self.start == 111

    def flip_sites(self):
        m, n = self.patches[40].ids, self.patches[41].ids
        a, b, c, d, w = m[0], m[2], m[3], m[5], n[6]
        assert (n[1], n[0]) == (a, b)
        return a, b, c, d, w


RIM = (0, 1, 2)


def check_disk(pos, rim, faces, parents):
    """Strict orientation, link, parent-triangle, free-edge and reflex checks."""
    assert len(set(pos)) == len(pos)
    inc = incidence(faces)
    walls = set(subfaces(rim))
    assert {e for e, f in inc.items() if len(f) == 1} == walls
    assert all(len(f) in (1, 2) for f in inc.values())
    assert len(pos) - len(inc) + len(faces) == 1
    nb = [set() for _ in pos]
    oriented = set()
    for f in faces:
        a, b, c = f
        z = det(pos[a], pos[b], pos[c])
        assert z, ("flat triangle", f)
        for u, v in cycle_edges(f if z > 0 else tuple(reversed(f))):
            assert (u, v) not in oriented, ("fold", f, u, v)
            oriented.add((u, v))
            nb[u].add(v)
            nb[v].add(u)
    assert set(cycle_edges(rim)) <= oriented
    assert set(parents) == set(range(len(pos))) - set(rim)
    for i, (a, b) in parents.items():
        assert simplex(i, a, b) in faces
        assert len(nb[i]) >= 4
        for w in nb[i] - {a, b}:
            assert inside(pos, i, (a, b, w)), ("cone", i, a, b, w)
        walls.update((simplex(i, a), simplex(i, b)))
    assert len(walls) == 2 * len(pos) - 3
    for (a, b), ff in inc.items():
        if len(ff) == 1:
            continue
        c, d = [other(f, (a, b)) for f in ff]
        assert crosses(pos, a, b, c, d) == ((a, b) not in walls)
        if (a, b) in walls:
            v, u = (a, b) if b in parents.get(a, ()) else (b, a)
            assert inside(pos, v, (u, c, d))
    return walls, inc


class Copy:
    """Insert the normalized template using the projective map in the paper."""
    def __init__(self, disk, template, rim, ratio):
        self.rim = rim
        disk.modules.append(self)
        local = template.disk
        f = dict(enumerate(rim))
        for i, (a, b) in local.parents.items():
            x, y, d = local.pos[i]
            f[i] = disk.add(rim, (d-x-y, ratio*x, ratio*y), (f[a], f[b]))
        self.labels = f
        self.template = template
        self.faces = {self.translate(t) for t in local.faces}
        disk.faces.update(self.faces)

    def translate(self, t):
        return simplex(*(self.labels[j] if j != -1 else -1 for j in t))

    def flip_sites(self):
        return tuple(self.labels[j] for j in self.template.flip_sites())


class Layer:
    def __init__(self, disk, outer, long):
        a, b, c = self.outer = outer
        if long:
            x = disk.add(outer, (49, 50, 1), (a, b))
            y = disk.add(outer, (2, 49, 49), (b, c))
            z = disk.add(outer, (49, 2, 49), (c, a))
            m = disk.add(outer, (71, 24, 5), (a, x))
        else:
            x = disk.add(outer, (2, 2, 1), (a, b))
            y = disk.add(outer, (1, 2, 2), (b, c))
            z = disk.add(outer, (2, 1, 2), (c, a))
            m = x
        self.inner = m, y, z
        self.faces = [simplex(a, b, x), simplex(b, c, y), simplex(c, a, z),
                      simplex(a, m, z), simplex(b, x, y), simplex(c, y, z)]
        if long:
            self.faces += [simplex(a, x, m), simplex(m, x, y)]
        self.hole = simplex(m, y, z)
        disk.faces.update(self.faces)
        self.fill = {}


def check_assembly(disk):
    pos, faces, parents = disk.pos, disk.faces, disk.parents
    walls, inc = check_disk(pos, RIM, faces, parents)
    charged, regions, repairs, sites = set(), set(), set(), set()
    protected = {f for f in faces if set(subfaces(f)) <= walls}
    for module in disk.modules:
        m = module.template
        assert not sites.intersection(module.labels.values())
        sites.update(module.labels.values())
        direct, ports, pieces = set(), set(), set()
        macro = [module.translate(t) for t in m.t]
        core_inc = incidence(macro)
        for e, (t, u) in core_inc.items():
            i, j = macro.index(t), macro.index(u)
            if e in walls:
                assert not (i in U and j in U)
                direct.add(e)
                continue
            assert {i, j} == {OPEN, 17} or (i in U and j in U)
            f, g = inc[e]
            assert not pieces & {f, g}
            pieces.update({f, g})
            border = (set(subfaces(f)) | set(subfaces(g))) - {e}
            assert len(border) == 4 and border <= walls
            ports.update(border)
        this_group = direct | ports
        assert not this_group.intersection(subfaces(RIM))
        assert not this_group & charged
        charged |= this_group
        this_region = module.faces | pieces
        assert not this_region & regions
        regions |= this_region
        assert len(this_region) == 224 and len(this_group) == 130
        outside = {e for e, fs in incidence(this_region).items() if len(fs) == 1}
        assert len(outside) == 4 and outside <= this_group
        assert all(len(common(t, RIM)) <= 1 for t in this_region)
        assert len(pieces) == 44 and len(direct) == 44
        for j in range(44):
            if j == OPEN:
                continue
            fs = (m.patches[j].triangles if j in m.patches else {m.t[j]})
            fs = {module.translate(f) for f in fs}
            if j == 17:
                assert fs <= pieces
            else:
                assert (fs & protected) - pieces, ("missing protected triangle", j)
        a, b, c, d, w = module.flip_sites()
        assert crosses(pos, a, b, d, w), ("first crossing", a, b, d, w)
        assert crosses(pos, a, d, c, w), ("second crossing", a, d, c, w)
        assert simplex(a, d) in this_group
        repairs.add(simplex(a, d))
    print("Full disk", len(pos), "sites,", len(walls), "blocked edges,",
          len(protected)+1, "blocked triangles including the opening")
    return walls, repairs, charged, regions, protected


def repair(m):
    """The path through 40 and 41 from side 01 of 40 to side 12 of 40."""
    a, b, c, d, w = m.flip_sites()
    f, g = m.patches[40].face, m.patches[41].face
    return ([cone(f(q)) for q in ['016', '036']] + [simplex(-1, a, c, w)] +
            [cone(g(q)) for q in '146 346 345 145 125 025 035 036'.split()] +
            [simplex(-1, b, d, w), simplex(a, b, d, w),
             simplex(a, d, c, w), simplex(-1, d, c, w)] +
            [cone(f(q)) for q in '345 346 146 145 125'.split()])


def section_order(copy, entry, exit_, punctured=False):
    if entry is None:
        return section_order(copy, exit_, None, punctured)[::-1]
    m = copy.template
    doors = {copy.translate(common(m.t[j], m.t[OPEN])): j for j in G[OPEN]}
    if exit_ is None:
        path = [OPEN] + END_ROUTES[doors[entry]]
    else:
        unused, = set(G[OPEN]) - {doors[entry], doors[exit_]}
        r = (OMIT if punctured else ROUTES)[unused]
        path = r if r[1] == doors[entry] else [OPEN] + r[:0:-1]
        assert path[1] == doors[entry] and path[-1] == doors[exit_]
    result = []
    for i in range(1, len(path)):
        j = path[i]
        before = path[i-1]
        after = path[(i+1) % len(path)]
        if j == 40 and exit_ is not None and not punctured:
            assert {before, after} == {34, 39}
            bridge = repair(m)
            result += bridge if before == 34 else bridge[::-1]
        elif j in m.patches:
            a, b = common(m.t[j], m.t[before]), common(m.t[j], m.t[after])
            result += m.patches[j].route(a, b)
        else:
            result.append(cone(m.t[j]))
    return [copy.translate(t) for t in result]


def crossvec(a, b):
    return tuple(a[j]*b[k] - a[k]*b[j] for j, k in [(1, 2), (2, 0), (0, 1)])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def lift(disk, walls):
    """Positive edge coefficients and a convex lifting, in homogeneous coordinates."""
    pos, faces = disk.pos, disk.faces
    inc = incidence(faces)
    nb = [set() for _ in pos]
    for a, b in inc:
        nb[a].add(b)
        nb[b].add(a)
    # Unit coefficients for the homogeneous determinants give positive
    # affine weights D_i D_j, where D_i is the last entry of pos[i].
    stress = {e: Q(1) for e in inc if e not in walls}
    for i, (a, b) in reversed(list(disk.parents.items())):
        for u, v in [(a, b), (b, a)]:
            n = det(pos[i], pos[u], pos[v])
            amount = -sum(stress[simplex(i, j)] * det(pos[i], pos[j], pos[v])
                          for j in nb[i] - {a, b}) / n
            assert amount > 0
            stress[simplex(i, u)] = amount
    scale = lcm(*(w.denominator for w in stress.values()))
    weights = {e: w.numerator * (scale // w.denominator) for e, w in stress.items()}
    root = min(faces)
    plane = {root: (0, 0, 0)}
    stack = [root]
    while stack:
        f = stack.pop()
        for e in subfaces(f):
            if len(inc[e]) == 1:
                continue
            g, = [u for u in inc[e] if u != f]
            a, b = e
            if det(pos[a], pos[b], pos[other(f, e)]) < 0:
                a, b = b, a
            h = tuple(v-weights[e]*w for v, w in zip(plane[f], crossvec(pos[a], pos[b])))
            if g in plane:
                assert plane[g] == h
            else:
                plane[g] = h
                stack.append(g)
    assert set(plane) == faces
    heights = {}
    for f, h in plane.items():
        for i in f:
            value = dot(h, pos[i])
            assert heights.setdefault(i, value) == value
    for f, h in plane.items():
        for j, x in enumerate(pos):
            if j not in f:
                assert dot(h, x) < heights[j]
    base = (heights[1] - heights[0], heights[2] - heights[0], heights[0])
    hh = [heights[i]-dot(base, x) for i, x in enumerate(pos)]
    assert hh[:3] == [0]*3 and max(hh[3:]) < 0
    shift = 1 + max((-v)//x[2] for v, x in zip(hh, pos))
    points = {i: (*r, v+shift*r[2]) for i, (r, v) in enumerate(zip(pos, hh))}
    points[-1] = (0, 0, 0, 1)
    assert all(x[3] > 0 for x in points.values())
    print("Strict supports", len(faces), "max homogeneous bits",
          max(t.bit_length() for p in points.values() for t in p))
    return points, [-z for z in hh]


def orient(points, face, j):
    q = [points[i] for i in (*face, j)]
    return sum((-1 if i%2 == 0 else 1) * p[3] *
               det(*(w[:3] for w in q[:i] + q[i+1:])) for i, p in enumerate(q))


def change(cells, face, endpoints, points):
    """Check the unique affine circuit before applying the exchange."""
    u, v = endpoints
    five = face + endpoints
    assert len(set(five)) == 5
    signs = []
    for i in range(5):
        remaining = five[:i] + five[i+1:]
        signs.append((-1)**i * orient(points, remaining[:3], remaining[3]))
    assert all(x * signs[0] > 0 for x in signs[:3])
    assert all(x * signs[0] < 0 for x in signs[3:])
    old = {simplex(*face, u), simplex(*face, v)}
    new = {simplex(*e, u, v) for e in subfaces(face)}
    assert old <= cells and not (new & cells)
    assert not any(u in t and v in t for t in cells)
    cells.difference_update(old)
    cells.update(new)
