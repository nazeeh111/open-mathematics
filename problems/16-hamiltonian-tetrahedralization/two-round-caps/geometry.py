"""Reproduce exact spatial tests of the two flips, using check.py for the disks.

All arithmetic is integer or rational. The examples have 65, 84 and 289 vertices. Independently
of the abstract routing checks, verify strict hull supports, piercing in three
dimensions, unchanged exterior triangles, volume and every path contact.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm

from check import A, B, H, CLOSED, PENDANT, cap, common, incidence, insertion, pairs, simplex, sphere

P = -1
OPEN = (0, 1, 2)
OLD = [(0, 1, 3), (0, 2, 3), (1, 2, 3)]
LOCAL = cap()


def labels():
    out = []
    for k, rim in enumerate(OLD):
        rho = dict(zip(LOCAL[0], rim))
        for i, v in enumerate(range(3, 23)):
            rho[v] = 4 + i + 20*k
        out.append([insertion(t, rho) for t in LOCAL])
    return out


PATCH = labels()
FAR = [f for row in PATCH for f in row[1:]]
HULL = FAR + [simplex((P, *side)) for side in combinations(OPEN, 2)]


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def mul(c, u):
    return tuple(c*a for a in u)


def line(a, b):
    x, y = a
    u, v = b
    return (y-v, u-x, x*v-y*u)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def area(q, a, b, c):
    return dot(line(q[a], q[b]), (*q[c], 1))


def weight(a, b):
    i, j = sorted((a, b))
    return 1 + ((i+11)*(j+17)) % 5


def weighted_embedding(edges, rim):
    """Eliminate the equations for weighted averages and back-substitute."""
    xy = {v: (i, i*i) for i, v in enumerate(rim)}
    matrix = defaultdict(dict)
    for a, b in edges:
        matrix[a][b] = matrix[b][a] = Q(weight(a, b))
    remain = set(matrix) - set(rim)
    stack = []
    while remain:
        v = min(remain, key=lambda u: (len(matrix[u]), u))
        remain.remove(v)
        row = matrix.pop(v)
        total = sum(row.values())
        alpha = {u: w/total for u, w in row.items()}
        stack.append((v, alpha))
        for u in row:
            del matrix[u][v]
        for i, j in combinations(row, 2):
            new = matrix[i].get(j, 0) + alpha[i]*row[j]
            matrix[i][j] = matrix[j][i] = new
    for v, row in reversed(stack):
        xy[v] = tuple(sum(row[w]*xy[w][k] for w in row) for k in (0, 1))
    assert sorted(xy) == list(range(len(xy)))
    return [xy[i] for i in range(len(xy))]


def coordinates(far, hull, rim):
    sphere(hull)
    edges = incidence(far)
    raw = weighted_embedding(edges, rim)
    factor = lcm(*(z.denominator for p in raw for z in p))
    q = [tuple(int(z*factor) for z in p) for p in raw]
    planes = {0: (0, 0, 0)}
    todo = [0]
    while todo:
        i = todo.pop()
        for a, b in combinations(far[i], 2):
            row = edges[a, b]
            if len(row) == 1:
                continue
            j, = set(row) - {i}
            c, = set(far[j]) - {a, b}
            orientation = area(q, a, b, c)
            assert orientation
            jump = weight(a, b) * (1 if orientation > 0 else -1)
            h = add(planes[i], mul(jump, line(q[a], q[b])))
            if j not in planes:
                planes[j] = h
                todo.append(j)
            assert planes[j] == h
    assert len(planes) == len(far)
    height = [max(dot(z, (*point, 1)) for z in planes.values()) + 1 for point in q]
    assert min(height) > 0
    physical = {v: (*q[v], 1, height[v]) for v in range(len(raw))}
    physical[P] = (0, 0, 0, 1)
    if len(physical) < 100:
        for f in hull:
            signs = {sign(det4(physical, (*f, v))) for v in physical if v not in f}
            assert len(signs) == 1 and 0 not in signs
    else:
        # Verify every far support by its exact lifted plane. A lateral
        # support at P is equivalent to a supporting line of the rim.
        for i, f in enumerate(far):
            assert {j for j, site in enumerate(q)
                    if dot(planes[i], (*site, 1)) + 1 == height[j]} == set(f)
        for a, b in pairs(rim, True):
            assert all(area(q, a, b, v) > 0 for v in range(len(q)) if v not in (a, b))
    return q, height, physical


def sign(x):
    return (x > 0) - (x < 0)


def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) + a[1]*(b[2]*c[0]-b[0]*c[2])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def det4(points, f):
    a, b, c, d = (points[i] for i in f)
    return (-a[3]*det3(b, c, d) + b[3]*det3(a, c, d)
            - c[3]*det3(a, b, d) + d[3]*det3(a, b, c))


def measure(points, cells):
    volume = Q()
    for f in cells:
        z = abs(det4(points, f))
        assert z
        six = Q(z)
        for v in f:
            six /= points[v][-1]
        volume += six
    return volume


def boundary(cells):
    counts = Counter(s for f in cells for s in combinations(f, 3))
    assert max(counts.values()) <= 2
    return {f for f in counts if counts[f] == 1}


def flip(points, cells, face, tips):
    """Signed 5-point minors put the two tips on one side of the Radon partition."""
    assert len(set(tips) | set(face)) == 5
    rows = (*face, *tips)
    signs = [(-1)**i*sign(det4(points, rows[:i]+rows[i+1:])) for i in range(5)]
    a = signs[0]
    assert a and signs == [a, a, a, -a, -a]
    old = {simplex((*face, t)) for t in tips}
    new = {simplex((*e, *tips)) for e in combinations(face, 2)}
    assert old <= cells and cells.isdisjoint(new)
    assert boundary(old) == boundary(new)
    assert measure(points, old) == measure(points, new)
    return (cells - old) | new


def port(k, a, b):
    row = PATCH[k]
    i, = [i for i, f in enumerate(row) if i and {a, b} <= set(f)]
    x, = set(row[i]) - {a, b}
    return i, x


def select(q, h, k):
    """Compare the two available slope ratios in a coarse triangle."""
    tests = []
    for j in set(range(3)) - {k}:
        a, b = common(OLD[k], OLD[j])
        c, = set(OLD[k]) - {a, b}
        d, = set(OLD[j]) - {a, b}
        _, y = port(k, a, b)

        def slope(v):
            weights = [area(q, a, b, v), area(q, b, c, v), area(q, c, a, v)]
            return Q(dot(weights, [h[c], h[a], h[b]]) - area(q, a, b, c)*h[v],
                     weights[0])
        eta, theta = slope(d), slope(y)
        assert min(eta, theta) > 0
        tests.append((eta/theta, j))
    return min(tests)[1]


def cones(j, walk):
    return [simplex((P, *PATCH[j][i])) for i in walk]


def exercise(q, h, points, k):
    j = select(q, h, k)
    l, = set(range(3)) - {j, k}
    a, b = common(OLD[j], OLD[k])
    d, = set(OLD[j]) - {a, b}
    index, x = port(j, a, b)
    guest, y = port(k, a, b)

    def crosses(i, j0, u, v):
        def sides(r, s, t, w):
            return area(q, r, s, t)*area(q, r, s, w) < 0
        return sides(i, j0, u, v) and sides(u, v, i, j0)

    assert crosses(a, b, y, d) and crosses(a, b, y, x)
    for a, b in [(a, b), (b, a)]:
        neighbor, = [i for i, f in enumerate(PATCH[j])
                     if i != index and {a, x} <= set(f)]
        z, = set(PATCH[j][neighbor]) - {a, x}
        if crosses(a, x, y, z):
            break
    assert crosses(a, x, y, z)
    original = {simplex((P, *f)) for f in FAR}
    first = flip(points, original, (P, a, b), (x, y))
    final = flip(points, first, (P, a, x), (y, z))
    assert len(original-final) == 3 and len(first-final) == 2
    assert boundary(final) == set(HULL)
    assert measure(points, final) == measure(points, original)

    # Directly assemble the order by face ownership, including the
    # unchanged third disk on the other side of the opening.
    walk = H[index][:]
    if a not in PATCH[j][walk[walk.index(neighbor)-1]]:
        walk.reverse()
    pos = walk.index(neighbor)
    assert common(PATCH[j][walk[pos-1]], PATCH[j][neighbor]) == simplex((a, z))
    n = B.index(guest)
    detour = B[n+1:] + B[:n]
    if a not in PATCH[k][detour[0]]:
        detour.reverse()
    path = (cones(j, walk[:pos]) + [simplex((P, a, y, z))]
            + cones(k, detour) + [simplex(f) for f in
              [(P, b, x, y), (a, b, x, y), (a, x, y, z), (P, x, y, z)]]
            + cones(j, walk[pos+1:]))
    excluded, _ = port(l, *common(OLD[l], OLD[k]))
    last = cones(l, A[excluded])
    for left in (path, path[::-1]):
        for right in (last, last[::-1]):
            if len(common(left[-1], right[0])) == 3:
                path = left + right
                break
        else:
            continue
        break
    assert simplex((P, *common(OLD[j], OPEN))) in set(combinations(path[0], 3))
    assert simplex((P, *common(OLD[l], OPEN))) in set(combinations(path[-1], 3))
    assert len(path) == len(final) and set(path) == final
    assert all(len(common(u, v)) == 3 for u, v in pairs(path))
    print(f"omitted {k}, neighbor {j}, flips at {a}-{b} and {a}-{x}, {len(path)} cells")


def rim_order(hull):
    link = defaultdict(set)
    for t in hull:
        if P in t:
            a, b = set(t) - {P}
            link[a].add(b)
            link[b].add(a)
    rim = [0]
    while len(rim) < len(link):
        rim.append(min(link[rim[-1]]-set(rim)))
    assert rim[0] in link[rim[-1]]
    return rim


def old_apex():
    """Three pendant groups attached to the same central disk in two rounds."""
    disks = []
    for i, rim in enumerate([OPEN, (P, 0, 1), (P, 0, 2), (P, 1, 2)]):
        rho = dict(zip(LOCAL[0], rim))
        rho.update({v: v + i*20 for v in range(3, 23)})
        disks.append([insertion(t, rho) for t in LOCAL])
    hull = [t for block in disks for t in block[1:]]
    far = [t for t in hull if P not in t]
    rim = rim_order(hull)
    q, _, points = coordinates(far, hull, rim)

    def crosses(i, j, u, v):
        return (area(q, i, j, u)*area(q, i, j, v) < 0 and
                area(q, u, v, i)*area(q, u, v, j) < 0)

    root = disks[0]
    main = CLOSED[1, 2, 5]
    first_flips = []
    second_flips = []
    blocks = {}
    for child in disks[1:]:
        a, b = child[0][1:]
        d, = set(OPEN) - {a, b}
        xrow, = [i for i in (1, 2, 5) if {a, b} <= set(root[i])]
        x, = set(root[xrow]) - {a, b}
        y, = set(child[5]) - {a, b}
        assert crosses(a, b, y, d) and crosses(a, b, y, x)
        for a, b in [(a, b), (b, a)]:
            i, = [k for k in main if {a, x} <= set(root[k])]
            z, = set(root[i]) - {a, x}
            if crosses(a, x, y, z):
                break
        assert crosses(a, x, y, z) and i not in blocks
        first_flips.append(((P, a, b), (x, y)))
        second_flips.append(((P, a, x), (y, z)))
        around = PENDANT[0]
        k = around.index(5)
        order = around[k+1:] + around[:k]
        if a not in child[order[0]]:
            order.reverse()
        route = ([simplex((P, a, y, z))]
                 + [simplex((P, *child[v])) for v in order]
                 + [simplex(f) for f in
                    [(P, b, x, y), (a, b, x, y), (a, x, y, z), (P, x, y, z)]])
        if a not in root[main[main.index(i)-1]]:
            route.reverse()
        blocks[i] = route

    original = {simplex((P, *f)) for f in far}
    cells = original
    for moves in (first_flips, second_flips):
        inputs = {simplex((*face, v)) for face, tips in moves for v in tips}
        assert len(inputs) == 2*len(moves) and inputs <= cells
        for face, tips in moves:
            cells = flip(points, cells, face, tips)
    walk = [f for i in main for f in blocks.get(i, [simplex((P, *root[i]))])]
    assert len(original-cells) == 9 and len(original) == 152
    assert len(walk) == len(cells) and set(walk) == cells
    assert all(len(common(a, b)) == 3 for a, b in pairs(walk, True))
    assert boundary(cells) == set(hull)
    assert measure(points, original) == measure(points, cells)
    print(f"old apex, {len(points)} sites, three simultaneous insertions, {len(walk)}-cell cycle")


def wedge():
    """A chordless disk whose Tutte cycle omits a line of three triangles."""
    old = [(6, i, i+1) for i in range(3)] + [(7, i, (i+1) % 6) for i in range(3, 6)]
    old += [(0, 6, 7), (3, 6, 7)] + [(P, i, (i+1) % 6) for i in range(6)]
    old = [simplex(t) for t in old]
    sphere(old)
    blocks = []
    for i, t in enumerate(old):
        rho = dict(zip(LOCAL[0], t))
        rho.update({v: v+5+20*i for v in range(3, 23)})
        blocks.append([insertion(f, rho) for f in LOCAL])
    hull = [t for row in blocks for t in row[1:]]
    far = [t for t in hull if P not in t]
    q, _, points = coordinates(far, hull, rim_order(hull))
    root = [6, 5, 4, 3, 7]

    def node(i, j):
        edge = set(common(old[i], old[j]))
        assert len(edge) == 2
        return next(k for k in (1, 2, 5) if edge <= set(blocks[i][k]))

    def tip(i, j):
        v, = set(blocks[i][node(i, j)]) - set(old[i])
        return v

    def crosses(a, b, u, v):
        return (area(q, a, b, u)*area(q, a, b, v) < 0 and
                area(q, u, v, a)*area(q, u, v, b) < 0)

    def allowed(i, j):
        d, = set(old[j]) - set(old[i])
        return crosses(*common(old[i], old[j]), tip(i, j), d)

    line = [6, 0, 1, 2, 7]
    for i in range(1, 4):
        for j in range(i, 4):
            assert allowed(line[i], line[i-1]) or allowed(line[j], line[j+1])
    targets = {}
    for i in range(8, 14):
        targets[i] = i-8
    for j in range(3):
        for i in range(1, 4):
            for z in [line[i-1], line[i+1]]:
                if line[i] not in targets and (z in root or z in targets) and allowed(line[i], z):
                    targets[line[i]] = z
    assert len(targets) == 9

    incoming = defaultdict(set)
    contacts = {}
    first, second = [], []
    for i, j in targets.items():
        assert allowed(i, j)
        a, b = common(old[i], old[j])
        y, x = tip(i, j), tip(j, i)
        assert crosses(a, b, x, y)
        incoming[j].add(node(j, i))
        for a, b in [(a, b), (b, a)]:
            face, = [t for t in blocks[j][1:] if {a, x} <= set(t) and b not in t]
            z, = set(face) - {a, x}
            if crosses(a, x, y, z):
                break
        assert crosses(a, x, y, z)
        contacts[i] = a, b, x, y, z
        first.append(((P, a, b), (x, y)))
        second.append(((P, a, x), (y, z)))

    def mesh_order(i, row):
        return [simplex((P, *blocks[i][v])) for v in row]

    walks = {i: mesh_order(i, PENDANT[0]) for i in range(8, 14)}
    for i in range(3):
        walks[i] = mesh_order(i, CLOSED[simplex(incoming[i])])
    main = []
    for k, i in enumerate(root):
        u, v = node(i, root[k-1]), node(i, root[(k+1) % len(root)])
        skip, = {1, 2, 5} - {u, v}
        assert incoming[i] <= {skip}
        row = (H if incoming[i] else A)[skip]
        main.extend(mesh_order(i, row if row[0] == u else row[::-1]))
    walks[-1] = main
    for walk in walks.values():
        assert all(len(common(a, b)) == 3 for a, b in pairs(walk, True))

    # Collapse a leaf only after all its incoming orders have been inserted.
    outstanding = set(targets)
    while outstanding:
        i = min(outstanding - {targets[k] for k in outstanding})
        outstanding.remove(i)
        j = targets[i] if targets[i] not in root else -1
        a, b, x, y, z = contacts[i]
        child = walks.pop(i)
        k = child.index(simplex((P, a, b, y)))
        detour = child[k+1:] + child[:k]
        if a not in detour[0]:
            detour.reverse()
        replacement = ([simplex((P, a, y, z))] + detour +
                       [simplex(t) for t in
                        [(P, b, x, y), (a, b, x, y), (a, x, y, z), (P, x, y, z)]])
        k = walks[j].index(simplex((P, a, x, z)))
        if a not in walks[j][k-1]:
            replacement.reverse()
        walks[j][k:k+1] = replacement

    original = {simplex((P, *face)) for face in far}
    cells = original
    for moves in (first, second):
        inputs = {simplex((*face, v)) for face, tips in moves for v in tips}
        assert len(inputs) == 2*len(moves) and inputs <= cells
        for face, tips in moves:
            cells = flip(points, cells, face, tips)
    walk, = walks.values()
    assert len(original-cells) == 27 and len(original) == 550
    assert len(walk) == len(cells) and set(walk) == cells
    assert all(len(common(a, b)) == 3 for a, b in pairs(walk, True))
    assert boundary(cells) == set(hull)
    # The 18 local volume identities telescope. Avoid forming a single
    # common denominator involving all 289 homogeneous point rows.
    assert all(det4(points, f) for f in cells)
    print(f"wedge, {len(points)} sites, {len(targets)} insertions, {len(walk)}-cell cycle")


if __name__ == "__main__":
    q, h, points = coordinates(FAR, HULL, OPEN)
    print(f"{len(points)} points, {len(HULL)} strictly supporting triangles")
    for slot in range(3):
        exercise(q, h, points, slot)
    old_apex()
    wedge()
