"""Replay transport compression for rectangular holes with one puncture each.

This is a test using actual tilings and the side-slope and size bounds for
the rectangular-hole corollary. It is not an unrestricted tiling solver.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import pairwise, product

from audit_transport_faces import (
    center,
    compare,
    draw,
    enclosing,
    faces,
    graph,
    midpoint,
    open_faces,
    skeleton,
)
from audit_transport_shells import dimensions, label, layer_counts, require, tiles
from transport_codec import _trace, ordinary
from transport_graph import chains
from transport_normal import encode, search, triangles, word


def wire_picture(w, h, d, t, boxes, holes, stats):
    # Draw in eighths. Use two separate leaves on either side of each
    # puncture, even if it has zero weights or the colors are the same.
    weights, colors, marks = draw(w, h, d, t, boxes, [])
    punctures = {}
    c = pow(t, -1, d)

    def wire(p, q, x, value):
        require(p[0] < q[0] and (p, q) not in weights)
        weights[p, q] = value % d
        colors[p, q] = x % d

    for x, y, u, v in holes:
        left, right = (8 * x + 2, 8 * y + 4), (8 * (x + u) - 2, 8 * y + 4)
        for j in range(y, y + v):
            wire(midpoint(x, j), left, x, c)
            wire(right, midpoint(x + u, j), x + u, c)
        p, r = (8 * x + 3, 8 * y + 4), (8 * x + 5, 8 * y + 4)
        wire(left, p, x, v * c)
        wire(r, right, x + u, v * c)
        marks.update((p, r))
        punctures[p] = punctures[r] = center(x, y)
        stats["equal colors"] += int(u % d == 0)
        stats["zero terminal weights"] += int(v % d == 0)

    adj, parts = graph(weights, colors, marks, d)
    panels = [faces(part, adj) for part in parts]
    anchors = {(x, y) for x, y, _, _ in holes}
    corners = set(punctures.values())
    tally = Counter()
    active = []
    for i, part in enumerate(parts):
        if part.isdisjoint(marks):
            seen = {pt for f in panels[i] for pt in enclosing(f, corners)}
            if not seen:
                continue
            tally.update(seen)
            stats["hidden"] += 1
            for x, _ in seen:
                k = sum(p[0] < x < q[0] for p in part for q in adj[p])
                require(k >= d and k % d == 0)
        active.append(i)
    require(max(tally.values(), default=0) <= h // (d * t))
    keep = set().union(*(parts[i] for i in active))
    weights = {e: value for e, value in weights.items() if e[0] in keep}
    for i in active:
        obstacles = corners.union({next(iter(parts[j])) for j in active if j != i})
        open_faces(weights, panels[i], obstacles, d, stats)
    while True:
        adj, _ = graph(weights, colors, marks, d)
        leaves = [
            p
            for p in adj
            if len(adj[p]) == 1 and p not in marks and adj[p][0] not in marks
        ]
        if not leaves:
            break
        for p in leaves:
            value = weights.pop(tuple(sorted((p, adj[p][0]))), 0)
            require(not value)
    require(marks <= set(adj))
    compare(skeleton(boxes + holes, []), anchors, weights, d, t, stats)
    retained = [
        (colors[e], {})
        for i in active
        for e in [next(k for k in weights if k[0] in parts[i])]
    ]
    for i, (_, edges) in zip(active, retained):
        for k, v in weights.items():
            if k[0] in parts[i]:
                edges[k] = v

    def fourths(p):
        x, y = punctures.get(p, p)
        require(not (x % 2 or y % 2))
        return x // 2, y // 2

    return [(j, u, list(map(fourths, arc))) for j, u, arc in chains(retained, d, marks)]


def binary_test(w, h, d, t, holes, code, n, eps, stats):
    # Record and independently recover all direction fields, terminal
    # colors, weights and crossing counts in the stated bit budget.
    ports, counts = code
    s = min(n, 2 + len(holes) * (1 + h // (d * t)))
    length = (128 * n).bit_length()
    require(len(ports) <= 16 * s and sum(map(len, ports.values())) <= 48 * s)
    fields = [len(ports)]
    for (x, y), fan in sorted(ports.items()):
        fields.extend((x + 2, y, len(fan)))
        for (u, v), (color, value) in sorted(fan.items()):
            dy = Fraction(v - y, abs(u - x))
            require(dy.denominator == 1 and dy % 2 == 0 and abs(dy) <= 4 * h)
            stats["steep"] += int(abs(dy) > 2 * h)
            fields.extend((int(u > x), 4 * h + int(dy), color, value))
    require(max(counts, default=0) < 12 * n)
    fields.extend(counts)
    require(len(fields) <= 10000 * s and all(0 <= v < 2**length for v in fields))
    raw = "".join(format(x, "0" + str(length) + "b") for x in fields)
    data = iter(int(raw[j : j + length], 2) for j in range(0, len(raw), length))
    actual = {}
    for _ in range(next(data)):
        x, y, degree = next(data) - 2, next(data), next(data)
        fan = actual[x, y] = {}
        for _ in range(degree):
            sx, sy = 2 * next(data) - 1, next(data) - 4 * h
            r = eps / max(1, abs(sy))
            fan[x + sx * r, y + sy * r] = next(data), next(data)
    recovered = list(data)
    require(ports == actual and counts == recovered)
    c = pow(t, -1, d)
    for x, y, u, v in holes:
        r, s0 = 4 * x + 2, 4 * y + 2
        require(
            actual[r, s0]
            == {
                (r - eps, s0): (x % d, (-v * c) % d),
                (r + eps, s0): ((x + u) % d, (v * c) % d),
            }
        )
    f, mult = triangles(w, h, actual, eps)
    stats["bits"] += len(raw)
    return _trace(f, mult, actual, recovered, d)


def path_test(w, h, d, t, boxes, holes, edges, n, eps, stats):
    # Form reference paths by breadth-first search on the exact physical
    # boundary graph. In particular no tile word formula is used as input.
    neighbors = skeleton(boxes + holes, [])
    todo = deque([(0, 0)])
    paths = {(0, 0): [(0, 0)]}
    while todo:
        p = todo.popleft()
        for q in neighbors[p]:
            if q not in paths:
                paths[q] = paths[p] + [q]
                todo.append(q)
    db = search(edges)
    signatures = []
    for x, y, u, v in holes:
        access = paths[x, y]
        steps = [
            (int(a == i), j - b if a == i else i - a)
            for (a, b), (i, j) in pairwise(access)
        ]
        start = [(4 * i, 4 * j) for i, j in access]
        target = (4 * x + 2, 4 * y + 2 - eps)
        actual = ordinary(word(start + [target], db, edges, d, n), d, t, 0, x)
        require(actual == label(d, steps), "target word")
        # A loop within the bottom left unit of this hole has the
        # same homotopy class as its entire perimeter.
        small = [(x, y + 1), (x + 1, y + 1), (x + 1, y), (x, y)]
        whole = [(1, v), (0, u), (1, -v), (0, -u)]
        around = start + [(4 * i, 4 * j) for i, j in small] + start[-2::-1]
        answer = ordinary(word(around, db, edges, d, n), d, t, 0, 0)
        require(
            answer == label(d, steps + whole + [(i, -k) for i, k in reversed(steps)])
        )
        signatures.append(answer)
        stats["perimeter queries"] += 1
    return tuple(signatures)


def audit(w, h, a, b, boxes, holes, stats):
    covered = set()
    for i, (x, y, u, v) in enumerate(boxes + holes):
        require(0 <= x <= w - u and 0 <= y <= h - v and min(u, v) > 0)
        if i < len(boxes):
            require({u, v} == {a, b})
        cells = set(product(range(x, x + u), range(y, y + v)))
        require(cells.isdisjoint(covered))
        covered.update(cells)
    require(len(covered) == w * h)
    n = 10 + w * h + w + h + a + b
    eps = Fraction(1, 100 * n**4)
    result = []
    for d, t in ((a, b), (b, a)):
        arcs = wire_picture(w, h, d, t, boxes, holes, stats)
        code, _ = encode(w, h, d, n, eps, arcs)
        edges = binary_test(w, h, d, t, holes, code, n, eps, stats)
        result.append(path_test(w, h, d, t, boxes, holes, edges, n, eps, stats))
        stats["graphs"] += 1
    stats["physical boards"] += 1
    return result


def main():
    stats = Counter()
    audit(
        5,
        5,
        2,
        3,
        [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)],
        [(2, 2, 1, 1)],
        stats,
    )
    audit(8, 6, 2, 3, [(0, 0, 2, 3), (0, 3, 2, 3)], [(2, 0, 6, 6)], stats)
    audit(
        8,
        6,
        2,
        3,
        [(0, 0, 2, 3), (0, 3, 2, 3)],
        [(2, 0, 4, 1), (2, 1, 4, 5), (6, 0, 2, 6)],
        stats,
    )
    audit(7, 7, 3, 4, [], [(0, 0, 7, 7)], stats)
    audit(1, 12, 3, 4, [], [(0, 0, 1, 12)], stats)
    audit(2, 7, 3, 4, [], [(0, 0, 1, 7)] + [(1, y, 1, 1) for y in range(7)], stats)
    audit(15, 1, 2, 5, [], [(0, 0, 15, 1)], stats)
    for d in (3, 4):
        w, h = dimensions(d, 2)
        signatures = set()
        for ks in layer_counts(d, 2):
            boxes = list(tiles(d, ks))
            x, y = 3 * (d + 1), d * (d + 1)
            audit(w, h, d, d + 1, boxes, [(x, y, 1, d)], stats)
            sig = audit(
                w, h, d, d + 1, boxes, [(x, y, 1, 1), (x, y + 1, 1, d - 1)], stats
            )
            signatures.add(sig[0][0])
        require(len(signatures) == d - 1)
        print(f"d={d}, q=2 | {d - 1} based loop words")
    require(stats["steep"] and stats["equal colors"] and stats["zero terminal weights"])
    print(dict(stats))
    print("PASS")


if __name__ == "__main__":
    main()
