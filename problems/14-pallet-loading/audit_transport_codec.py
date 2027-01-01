"""Audit binary transport records on all paths in a tile skeleton.

This replay uses an independent sweep through the decoded edges. The
change of frame test at each skeleton vertex checks every based loop,
including combinations of loops. The additional vacancy checks address
open paths to all vacancy corners.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import lcm
from random import Random

from audit_transport_faces import skeleton
from audit_transport_shells import dimensions, label, require, tiles
from transport_codec import dumps, loads, setup
from transport_graph import instance
from transport_normal import encode


def inverse(w):
    return tuple((axis, -length) for axis, length in reversed(w))


def scale(segments, eps, n):
    # Integer coordinates, with a further common factor s^2 to allow
    # translating every grid point by (1/s,1/s^2) before taking crossings.
    unit = eps.denominator
    for p, q in segments:
        for coord in p + q:
            unit = lcm(unit, coord.denominator)
    shift = (100 * n * unit) ** 3
    factor = unit * shift**2

    def integer(point):
        return tuple(int(x * factor) for x in point)

    edges = [(integer(p), integer(q), c, u) for (p, q), (c, u) in segments.items()]
    return edges, shift, factor


def directed(hits, d, t):
    word = []
    last = None
    for pos, c, u in sorted(hits):
        require(pos != last, "coincident intersections")
        last = pos
        word.extend(((0, c), (1, t * u), (0, -c)))
    return label(d, word)


def sweep(w, h, d, t, edges, shift, factor):
    # For each segment find all shifted vertical and horizontal grid
    # lines it crosses, and assign the crossing to a lattice edge.
    gap = 4 * factor
    table = defaultdict(list)
    for (x, y), (u, v), c, value in edges:
        for i in range(w + 1):
            where = gap * i + shift
            if not min(x, u) < where < max(x, u):
                continue
            r = Fraction((where - x) * (v - y), u - x) + y
            j = (r - 1) // gap
            require(r != 1 + j * gap)
            if 0 <= j < h:
                table[(i, j), (i, j + 1)].append((r, c, value if x < u else -value))
        for j in range(h + 1):
            where = gap * j + 1
            if not min(y, v) < where < max(y, v):
                continue
            r = Fraction((where - y) * (u - x), v - y) + x
            i = (r - shift) // gap
            require(r != shift + i * gap)
            if 0 <= i < w:
                table[(i, j), (i + 1, j)].append((r, c, value if y > v else -value))
    result = {}
    for (p, q), hits in table.items():
        result[p, q] = directed(hits, d, t)
        result[q, p] = inverse(result[p, q])
    return result


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def direct_segment(a, b, d, t, edges):
    hits = []
    for p, q, c, value in edges:
        if any(
            max(x, y) < min(u, v) or max(u, v) < min(x, y)
            for x, y, u, v in zip(a, b, p, q)
        ):
            continue
        i, j = orient(p, q, a), orient(p, q, b)
        if i * j > 0:
            continue
        k, r = orient(a, b, p), orient(a, b, q)
        if k * r > 0:
            continue
        require(i * j < 0 and k * r < 0, "nongeneric crossing")
        hits.append((Fraction(i, i - j), c, value if j > i else -value))
    return directed(hits, d, t)


def audit_paths(w, h, d, t, boxes, holes, segments, n, eps, stats):
    edges, shift, factor = scale(segments, eps, n)
    table = sweep(w, h, d, t, edges, shift, factor)
    neighbors = skeleton(boxes, holes)
    initial = direct_segment((0, 0), (shift, 1), d, t, edges)
    require(not initial)
    gauge = {(0, 0): ()}
    stack = deque([(0, 0)])
    while stack:
        p = stack.popleft()
        for q in neighbors[p]:
            # The original edge word B is known from the two endpoints.
            # The candidate word A is read by the shifted grid sweep.
            # The change C must satisfy C(q) = A^-1 C(p) B.
            a_inverse = table.get((q, p), ())
            x, y = p
            b = () if y == q[1] else ((0, x), (1, q[1] - y), (0, -x))
            word = label(d, a_inverse + gauge[p] + b)
            if q in gauge:
                require(gauge[q] == word, "closed path mismatch", p, q)
            else:
                gauge[q] = word
                stack.append(q)
    require(len(gauge) == len(neighbors))
    for i, j in holes:
        p = 4 * i * factor + shift, 4 * j * factor + 1
        q = (4 * i + 2) * factor, (4 * j + 2) * factor - int(eps * factor)
        require(
            gauge[i, j] == direct_segment(p, q, d, t, edges), "open path mismatch", i, j
        )
    stats["loop basis"] += 1 - len(gauge) + sum(map(len, neighbors.values())) // 2
    stats["vacancy paths"] += len(holes)
    stats["moved frames"] += sum(bool(v) for v in gauge.values())


def audit(w, h, a, b, tiles0, stats):
    for d, t in ((a, b), (b, a)):
        _, _, arcs, holes, _, n, eps = instance(w, h, a, b, tiles0, d)
        code, _ = encode(w, h, d, n, eps, arcs)
        params = w, h, a, b, d, holes
        bits = dumps(*params, code)
        segments = loads(*params, bits)
        audit_paths(w, h, d, t, tiles0, holes, segments, n, eps, stats)
        stats["encoded graphs"] += 1
        stats["encoded bits"] += len(bits)
        stats["decoded edges"] += len(segments)
        _, s, size, _ = setup(*params)
        malformed = [
            bits + "1",
            bits + size * "0",
            bits[:-size],
            bits[:-1] + "x",
            format(16 * s + 1, f"0{size}b") + bits[size:],
        ]
        for proposed in malformed:
            try:
                loads(*params, proposed)
            except ValueError:
                stats["syntax rejections"] += 1
            else:
                raise ArithmeticError("malformed input accepted")


def examples():
    yield 5, 5, 2, 3, [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)]
    yield 1, 1, 2, 3, []
    yield 2, 3, 2, 3, [(0, 0, 2, 3)]
    yield (
        7,
        6,
        2,
        3,
        [(0, y, 3, 2) for y in range(0, 6, 2)]
        + [(x, y, 2, 3) for x in (3, 5) for y in (0, 3)],
    )
    for d, choices in ((3, (1, 2)), (3, (2, 1)), (4, (2, 2))):
        yield *dimensions(d, 2), d, d + 1, list(tiles(d, choices))
    rng = Random(55)
    for i in range(8):
        w, h, a, b = 6, 5, 2, 3
        candidates = [
            (x, y, u, v)
            for u, v in ((a, b), (b, a))
            for x in range(w - u + 1)
            for y in range(h - v + 1)
        ]
        rng.shuffle(candidates)
        chosen, used = [], set()
        for x, y, u, v in candidates:
            new = {(i, j) for i in range(x, x + u) for j in range(y, y + v)}
            if new.isdisjoint(used):
                used.update(new)
                chosen.append((x, y, u, v))
        yield w, h, a, b, chosen


if __name__ == "__main__":
    stats = Counter()
    for args in examples():
        audit(*args, stats)
        print(*args[:4], dict(stats), flush=True)
    print("PASS")
