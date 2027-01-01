"""Compare compressed transport probes with paths on actual tile boundaries."""

from collections import Counter, deque
from itertools import pairwise, product
from random import Random

from audit_transport_faces import skeleton
from audit_transport_holes import wire_picture
from audit_transport_shells import dimensions, label, tiles

from encode_transport_probes import encode_units, from_arcs
from transport_copies import check
from transport_probes import Board, Projection, dumps, loads


def literal(system, node):
    r = system.r
    check(r.length[node] <= 20000)
    return tuple(r.letter(node, i) for i in range(r.length[node]))


def path_steps(path):
    steps = []
    for (x, y), (u, v) in pairwise(path):
        check(x == u or y == v)
        steps.append((0, u - x) if y == v else (1, v - y))
    return steps


def geometry(w, h, boxes, holes):
    atlas = {}
    for x, y, u, v in boxes + holes:
        check(0 <= x < x + u <= w and 0 <= y < y + v <= h)
        for point in product(range(x, x + u), range(y, y + v)):
            check(point not in atlas)
            atlas[point] = (x, y, u, v)
    check(len(atlas) == w * h)
    return atlas


def across(atlas, i, top):
    # Detour to the right of every crossed rectangle. In a rectangular
    # hole, the puncture is strictly left of the first interior grid line.
    # The transposed version passes above each puncture.
    y = 0
    path = [(i, 0)]
    while y < top:
        x0, y0, u, v = atlas[i, y]
        if i == x0:
            y += 1
            path.append((i, y))
        else:
            check(y0 == y and y + v <= top)
            path.extend([(x0 + u, y), (x0 + u, y + v), (i, y + v)])
            y += v
    return path


def compare(board, boxes, stats, rng):
    _, _, w, h = board.wall
    a, b = board.a, board.b
    holes = list(board.holes)
    atlas = geometry(w, h, boxes, holes)
    mirrored = geometry(
        h,
        w,
        [(y, x, v, u) for x, y, u, v in boxes],
        [(y, x, v, u) for x, y, u, v in holes],
    )
    if board.unit:
        data = encode_units(board, boxes)
    else:
        records = []
        for d, t in ((a, b), (b, a)):
            arcs = wire_picture(w, h, d, t, boxes, holes, Counter())
            records.append(from_arcs(board, d, arcs))
        data = dumps(board, records)
    systems = loads(board, data)
    stats["physical records"] += 1
    stats["bits"] += len(data)
    stats["tiles"] += len(boxes)
    stats["holes"] += len(holes)

    def exact(path, probe, kind):
        steps = path_steps(path)
        for sys in systems:
            expected = label(sys.d, steps)
            out = sys.query(probe)
            check(
                literal(sys, out) == expected,
                (sys.d, path, probe, expected, literal(sys, out)),
            )
            stats[kind] += 1

    for i in range(w):
        exact(across(atlas, i, h), [(i, 0), (i, h)], "vertical")
    for j in range(h):
        path = [(x, y) for y, x in across(mirrored, j, w)]
        exact(path, [(0, j), (w, j)], "horizontal")
    for x, y, _, _ in holes:
        exact([(0, 0)] + across(atlas, x, y), [(0, 0), (x, 0), (x, y)], "corner paths")
    for axis in (0, 1):
        extent = (w, h)[axis]
        for index in range((h, w)[axis]):
            cross = 1 - axis
            intervals = sorted(
                (z[axis], z[axis] + z[axis + 2])
                for z in holes
                if z[cross] <= index < z[cross] + z[cross + 2]
            )
            start = 0
            for end, nxt in intervals + [(extent, extent)]:
                if end > start:
                    for sys in systems:
                        proj = Projection(sys, axis, index, start, end)
                        stack = []
                        for z in sorted(boxes, key=lambda box: box[axis]):
                            if (
                                start <= z[axis] < end
                                and z[cross + 2] == sys.d
                                and z[cross] <= index < z[cross] + z[cross + 2]
                            ):
                                stack.append(z[cross] % sys.d)
                                if (
                                    len(stack) >= sys.d
                                    and len(set(stack[-sys.d :])) == 1
                                ):
                                    del stack[-sys.d :]
                                    stats["erased runs"] += 1
                        check(len(stack) == proj.count)
                        check([proj.phase(i) for i in range(proj.count)] == stack)
                        stats["projections"] += 1
                start = nxt
    links = skeleton(boxes + holes, [])
    parents = {(0, 0): None}
    todo = deque(parents)
    while todo:
        p = todo.popleft()
        for q in links[p]:
            if q not in parents:
                parents[q] = p
                todo.append(q)

    def down(p):
        route = []
        while p is not None:
            route.append(p)
            p = parents[p]
        return route

    # Fundamental cycles from all non-tree edges.
    loops = []
    for p in sorted(links):
        for q in sorted(links[p]):
            if p < q and parents[p] != q and parents[q] != p:
                path = down(p)[::-1] + down(q)
                exact(path, path, "basis loops")
                loops.append(path)
    pins = [(0, 0), (0, h), (w, 0), (w, h)]
    for x, y, u, v in holes:
        pins.extend(((x, y), (x + u, y), (x, y + v), (x + u, y + v)))
    for _ in range(5):
        path = down(rng.choice(pins)) + rng.choice(loops) + down(rng.choice(pins))[::-1]
        exact(path, path, "combined walks")


def examples():
    yield (
        Board(5, 5, 2, 3, [(2, 2, 1, 1)]),
        [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)],
    )
    yield Board(2, 3, 2, 3, []), [(0, 0, 2, 3)]
    yield Board(2, 2, 3, 4, [(x, y, 1, 1) for x in range(2) for y in range(2)]), []
    yield Board(7, 7, 3, 4, [(0, 0, 7, 7)]), []
    yield (
        Board(8, 6, 2, 3, [(2, 0, 4, 1), (2, 1, 4, 5), (6, 0, 2, 6)]),
        [(0, 0, 2, 3), (0, 3, 2, 3)],
    )
    yield (
        Board(4, 6, 2, 3, [(0, 0, 1, 2), (1, 0, 2, 2), (3, 0, 1, 2), (0, 5, 4, 1)]),
        [(0, 2, 2, 3), (2, 2, 2, 3)],
    )
    for d, ks in ((3, (1, 2)), (3, (2, 1)), (4, (2, 2))):
        w, h = dimensions(d, 2)
        x, y = 3 * (d + 1), d * (d + 1)
        boxes = list(tiles(d, ks))
        yield Board(w, h, d, d + 1, [(x, y, 1, d)]), boxes
        yield Board(w, h, d, d + 1, [(x, y, 1, 1), (x, y + 1, 1, d - 1)]), boxes


def invalid(stats):
    empty = [], []
    full = Board(3, 4, 3, 4, [(0, 0, 3, 4)])
    trivial = [], [(0, 0, 0, 0)]
    valid = dumps(full, [trivial, trivial])
    loads(full, valid)

    def reject(board, bits, reason=None):
        try:
            loads(board, bits)
        except ValueError as err:
            check(reason is None or str(err) == reason, (str(err), reason))
            stats["rejections"] += 1
            return
        raise ArithmeticError("invalid record accepted")

    for bad in (valid[:-1], valid + "0", valid + "0" * full.width, "x" + valid[1:]):
        reject(full, bad)
    for k in range(1, len(valid) // full.width):
        reject(full, valid[: k * full.width])
    test = [(1, 0, None)], [(0, 0, 0, 0)]
    reject(full, dumps(full, [test, trivial]), "cyclic copy")
    test = [(1, None, (0, 1))], [(0, 1, 0, 0)]
    reject(full, dumps(full, [test, trivial]), "wrong endpoint residues")
    test = [(1, None, (1, 1)), (1, None, (0, 2))], [(0, 2, 0, 0)]
    reject(full, dumps(full, [test, trivial]), "inconsistent shared vertex")
    bad = Board(1, 1, 2, 3, [])
    reject(bad, dumps(bad, [empty, empty]), "wrong outer word")
    big = Board(2**4096, 2**4096, 2, 3, [])
    forged = format(big.cap(2), "0" + str(big.width) + "b")
    reject(big, forged)
    # The label test has a real limitation. Height 12 makes both
    # perimeter words trivial, but no row fills width 5 with 3 and 4.
    false_positive = Board(5, 12, 3, 4, [])
    loads(false_positive, dumps(false_positive, [empty, empty]))
    check(all(3 * i + 4 * j != 5 for i in range(3) for j in range(3)))
    stats["label systems without a tiling"] += 1
    d = (1 << 4096) + 1
    for m in (d - 1, d + 17):
        height = m * (d + 1)
        board = Board(2 * d, height, d, d + 1, [])
        first, second = loads(board, dumps(board, [empty, empty]))
        p = Projection(first, 1, 2 * d - 1, 0, height)
        check(p.count == m % d and p.phase(p.count - 1) == 0)
        check(Projection(second, 1, 2 * d - 1, 0, height).count == 0)
        stats["huge grid probes"] += 1


if __name__ == "__main__":
    rng = Random(55)
    stats = Counter()
    invalid(stats)
    for board, boxes in examples():
        compare(board, boxes, stats, rng)
        print(board.wall[2:], dict(stats), flush=True)
    print("PASS")
