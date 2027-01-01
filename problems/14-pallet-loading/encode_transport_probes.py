"""Physical encoder for the binary probe format.

This is the construction side. It may work in the explicit numerical
size of the given tiling. The reader in transport_probes has no such
dependency. Coordinates used in the triangulation are in quarter units.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import pairwise, product
from math import lcm

from transport_graph import det, instance, key
from transport_normal import intersects, middle, search, trunc

from transport_copies import check
from transport_probes import dumps


def _triangulate(board, ports, eps):
    _, _, w, h = board.wall
    levels = defaultdict(set)
    for x, y, _, _ in board.holes:
        levels[4 * x + 2].add(4 * y + 2 - eps)
    stems = {x - 2 * eps for x in levels}
    stacks = defaultdict(list)
    vertical, horizontal = defaultdict(set), defaultdict(set)

    def mark(p):
        x, y = p
        vertical[x].add(y)
        horizontal[y].add(x)

    for x, y in sorted(ports):
        stacks[x].append(y)
        for u, v in product((-eps, eps), repeat=2):
            mark((x + u, y + v))
        sides = defaultdict(list)
        for p in ports[x, y]:
            left, right = p[0] == x - eps, p[0] == x + eps
            sides[left, right, p[1] == y - eps].append(p)
        for values in sides.values():
            for p, q in pairwise(sorted(values)):
                mark(middle(p, q))
    check(all((x, y + eps) in ports for x in levels for y in levels[x]))
    rect = []
    top, prev = 4 * h + 4, -4
    for x, ys in sorted(stacks.items()):
        if x in levels:
            stem = x - 2 * eps
            rect.append((prev, 0, stem, top))
            start = 0
            for y in sorted(levels[x]):
                mark((x, y))
                rect.append((stem, start, x - eps, y))
                start = y
            rect.append((stem, start, x - eps, top))
        else:
            rect.append((prev, 0, x - eps, top))
        low = 0
        for y in ys:
            rect.append((x - eps, low, x + eps, y - eps))
            low = y + eps
        rect.append((x - eps, low, x + eps, top))
        prev = x + eps
    rect.append((prev, 0, 4 * w + 4, top))
    for x, y, r, t in rect:
        check(x < r and y < t)
        for p in ((x, y), (x, t), (r, y), (r, t)):
            mark(p)
    triangles = []
    for x, y, r, t in rect:
        ctr = middle((x, y), (r, t))
        sides = [(s, y) for s in sorted(horizontal[y]) if x <= s < r]
        sides += [(r, s) for s in sorted(vertical[r]) if y <= s < t]
        sides += [(s, t) for s in sorted(horizontal[t], reverse=True) if x < s <= r]
        sides += [(x, s) for s in sorted(vertical[x], reverse=True) if y < s <= t]
        for p, q in pairwise(sides + [sides[0]]):
            check(det(ctr, p, q) > 0)
            triangles.append((ctr, p, q))
    multiplicity = Counter(
        key(p, q) for v in triangles for p, q in pairwise(v + (v[0],))
    )
    check(set(multiplicity.values()) <= {1, 2})
    return stems, triangles, multiplicity


def _displace(path, unit, scale):
    def move(p):
        return p[0] + F(1, unit * scale), p[1] + F(1, unit * scale**2)

    result = [path[0]]
    for i, (p, q) in enumerate(pairwise(path)):
        if i == 0 or i == len(path) - 2:
            result.append(move(middle(p, q)))
        result.append(move(q))
    result[-1] = path[-1]
    return result


def _arc_counts(n, mult, subarcs):
    # Use a common denominator for all unshifted endpoints. The extra
    # translated midpoints ensure genericity next to the fixed ports.
    unit = 2
    for path in subarcs:
        for point in path:
            for value in point:
                unit = lcm(unit, value.denominator)
    for p, q in mult:
        for value in p + q:
            unit = lcm(unit, value.denominator)
    unit *= 2
    scale = (100 * n * unit) ** 4
    data = Counter()
    table = search([side for side, v in mult.items() if v == 2])
    for arc in subarcs:
        stack = []
        for _, edge, _ in intersects(_displace(arc, unit, scale), table):
            if stack and stack[-1] == edge:
                stack.pop()
            else:
                stack.append(edge)
        data.update(stack)
    return data


def from_arcs(board, d, arcs):
    """Return a copy scheme and ranges from genuine reduced transport arcs."""
    eps = F(1, 100 * board.n**4)
    ports = defaultdict(dict)
    paths = []
    for color, u, points in arcs:
        x, y = points[0], points[-1]
        p, q = trunc(x, points[1], eps), trunc(y, points[-2], eps)
        check(p not in ports[x] and q not in ports[y] and p != q)
        ports[x][p] = color, u
        ports[y][q] = color, (-u) % d
        paths.append([p, *points[1:-1], q])
    stems, faces, mult = _triangulate(board, ports, eps)
    counts = _arc_counts(board.n, mult, paths)
    labels = {}
    boundary = [e for e, n in mult.items() if n == 1]
    for fan in ports.values():
        for z, value in fan.items():
            hits = [(p, q) for p, q in boundary if p < z < q and det(p, q, z) == 0]
            check(len(hits) == 1 and hits[0] not in labels)
            counts[hits[0]] = 1
            labels[hits[0]] = value
    neighbors = {}
    for a, b, c in faces:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            if mult[key(x, y)] == 2:
                neighbors[x, y] = z

    def order(side):
        p, q = side
        return (0 if p[0] == q[0] and p[0] in stems and p < q else 1, p, q)

    starts = {}
    ends = {}
    position = 0
    sides = sorted(neighbors, key=order)
    for p, q in sides:
        starts[p, q] = position
        position += counts[key(p, q)]
        ends[p, q] = position
    entries = []
    for p, q in sides:
        z = neighbors[p, q]
        i, j, k = counts[key(p, q)], counts[key(q, z)], counts[key(p, z)]
        left, rem = divmod(i + k - j, 2)
        check(not rem and 0 <= left <= min(i, k) and i - left <= j)
        for start, end, m, offset in ((p, z, left, 0), (z, q, i - left, j - i + left)):
            if not m:
                continue
            if (start, end) in starts:
                entries.append((m, starts[start, end] + offset, None))
            else:
                check(m == 1 and offset == 0)
                entries.append((1, None, labels[key(start, end)]))
    spans = []
    for i, j, _, _ in board.holes:
        x, y = 4 * i + 2, 4 * j + 2 - eps
        stem = x - 2 * eps
        a = starts[next(e for e in sides if e[0] == (stem, 0) and e[1][0] == stem)]
        b = ends[
            next(
                e
                for e in sides
                if e[1] == (stem, y) and e[0][0] == stem and e[0][1] < y
            )
        ]
        link = ((stem, y), (x - eps, y))
        spans.append((a, b, starts[link], ends[link]))
    check(sum(z[0] for z in entries) == position)
    return entries, spans


def encode_units(board, boxes):
    """Encode a supplied layout with unit holes listed in the given order."""
    check(board.unit)
    _, _, w, h = board.wall
    records = []
    for d in board.a, board.b:
        _, _, arcs, holes, _, _, _ = instance(w, h, board.a, board.b, boxes, d)
        check(holes == {(x, y) for x, y, _, _ in board.holes})
        records.append(from_arcs(board, d, arcs))
    return dumps(board, records)
