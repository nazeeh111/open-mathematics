"""Replay short tree paths and rectangular tilings with multiple holes.

Uses only the Python standard library and the accompanying tiling readers.
The independent exact cover and direct cell painter are in audit_flat_masks.py.
"""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from labeled import extend, inverse, plus, sides
from stair_reader import append, boundary

from audit_flat_masks import box, exact, mask, need, paint
from flat_masks import Mask, contours, prepare, verify


def lines(shape, axis):
    ranges = {}
    for x, y in shape:
        s, z = (x, y) if axis == 0 else (y, x)
        ranges.setdefault(z, []).append(s)
    for z, row in sorted(ranges.items()):
        l = r = min(row)
        for t in sorted(row):
            if t > r + 1:
                yield z, l, r + 1
                l = t
            r = t
        yield z, l, r + 1


def outside(shape, axis, d, h, q):
    """Inverse construction with old left margin qh, right margin (d−q)h."""
    outer = set()
    for z, l, r in lines(shape, axis):
        for t in range(l - q * h, r + (d - q) * h):
            outer.add((t, z) if axis == 0 else (z, t))
    return outer


def tiles(layer, axis, d, h):
    """Tile each d-thick horizontal or vertical slab by simple cell deletion."""
    rem = layer.copy()
    result = []
    w, t = (h, d) if axis == 0 else (d, h)
    for x, y in sorted(layer):
        if (x, y) in rem:
            tile = box(x, y, w, t)
            need(tile <= rem, "cell layer fails", x, y, w, t)
            rem -= tile
            result.append((x, y, w, t))
    need(not rem)
    return result


def moved(shape, motion):
    return {(x + motion[0], y + motion[1]) for x, y in shape}


def new_steps(old, d):
    packed = [0] * len(old)
    for i in range(2):
        count = sum(old[i::2])
        for j in range(i, len(old), 2):
            packed[j] = min(d, count)
            count -= packed[j]
        need(count == 0)
    return packed


def check_layers(d, h, length, seed, counters):
    rng = Random(seed)
    first = rng.randrange(2)
    axes = [(i + first) % 2 for i in range(length)]
    old = [rng.randint(1, d - 1) for _ in axes]
    new = new_steps(old, d)
    # A staircase disk with changing horizontal offsets modulo h.
    core = set()
    for j in range(3):
        core.update(box(d * j, d * j, 2 * d * h, d))
    E = [core]
    for axis, q in reversed(list(zip(axes, old))):
        E.append(outside(E[-1], axis, d, h, q))
    E.reverse()
    motion = [(0, 0)]
    F = [E[0]]
    for i, axis in enumerate(axes):
        vector = list(motion[-1])
        vector[axis] += h * (new[i] - old[i])
        motion.append(tuple(vector))
        F.append(moved(E[i + 1], vector))
        need(F[-1] <= F[-2])
    need(F[-1] == E[-1] and motion[-1] == (0, 0))

    def replay(chain, steps):
        packing = []
        for i, axis in enumerate(axes):
            packing.extend(tiles(chain[i] - chain[i + 1], axis, d, h))
        # Leave the final E as a hole with a nonrectangular border.
        target = E[0] - E[-1]
        grids = tuple((x, y, w, z, w, z) for x, y, w, z in packing)
        need(paint(grids) == target)
        graph = sides(packing)
        labels = [extend(graph, {min(graph): ()}, m) for m in (d, h)]
        need(None not in labels)
        g = ()
        for i, shape in enumerate(chain):
            if i:
                g = append(g, axes[i - 1], h * steps[i - 1], d)
            for p, adj in boundary(shape).items():
                need(p in graph)
                if len({p[0] == q[0] for q in adj}) > 1:
                    need(labels[0][p] == g, i, p, labels[0][p], g)
        counters["physical layer tiles"] += len(packing)
        return labels[0], labels[1], g

    before, left, g = replay(E, old)
    after, right, f = replay(F, new)
    need(len(g) == length and len(f) <= 2)
    factor = plus(f, inverse(g, d), d)
    for j, offset in enumerate(motion):
        for x, y in boundary(E[j]):
            v = x + offset[0], y + offset[1]
            need(left[x, y] == right[v], "other group", j, (x, y))
            if j == length:
                need(plus(factor, before[x, y], d) == after[v])
            counters["carried labels"] += 1
        if j and set(boundary(F[j - 1])) & set(boundary(F[j])):
            counters["new perimeter contacts"] += 1
    counters["compressed paths"] += 1
    counters["layers"] += length
    counters["nonzero translations"] += sum(v != (0, 0) for v in motion)


def compare(F, a, b, counters, category):
    board = mask(F)
    try:
        t = len(contours(board, a, b))
    except ValueError:
        return
    if t < 2 and category != "nonrectangular":
        return
    result = prepare(board, a, b)
    solved = None if result is None else result.solve()
    truth = exact(F, a, b)
    need((solved is not None) == truth, board, a, b, solved, truth)
    if solved is not None:
        need(verify(board, a, b, solved) and paint(solved) == F)
    counters["decisions"] += 1
    counters["positive" if truth else "negative"] += 1
    counters[category] += 1
    counters["multiple holes"] += t >= 2
    counters["scaled"] += gcd(a, b) > 1
    counters["peeling"] += min(a, b) == gcd(a, b)


def decisions(counters):
    for a, b in ((1, 2), (1, 3), (2, 3), (2, 4), (2, 2), (4, 6)):
        full = box(0, 0, 4 * b, 4 * a)
        for x in range(1, b + 1):
            for y in range(1, a + 1):
                u = x + b + 1
                v = y
                first = box(x, y, b, a)
                second = box(u, v, b, a)
                compare(full - first - second, a, b, counters, "two rectangles")
                second = box(x + b, y + a, b, a)
                compare(full - first - second, a, b, counters, "point contact")
                missing = box(x, y, 2 * b, a) | box(x, y + a, b, a)
                compare(full - missing, a, b, counters, "nonrectangular")


def large():
    """Two rectangular holes and one nonrectangular hole, 4097-bit sides."""
    b = 2**4096 + 1
    a = 2
    template = box(0, 0, 6, 5)
    template -= {(1, 1), (3, 1), (3, 2), (4, 1), (1, 3)}
    src = mask(template)
    original = Mask(
        tuple(b * x for x in src.xs),
        tuple(tuple((a * b * y, a * b * z) for y, z in col) for col in src.columns),
    )
    need(len(contours(original, a, b)) == 3)
    plan = prepare(original, a, b)
    need(plan is not None)
    out = plan.solve(500)
    need(verify(original, a, b, out))
    need(not verify(original, a, b, out[1:]))
    print(
        "3 holes, bits of b",
        b.bit_length(),
        "compressed cells",
        sum(S.mask.area for S in plan.pieces),
        "grids",
        len(out),
        "tile count bits",
        (original.area // (a * b)).bit_length(),
        flush=True,
    )


def branch():
    """The three length-three arms in the two-hole example."""
    from labeled import solve

    from flat_masks import _assignments, _boundary_parts, _tests

    F = box(0, 0, 54, 34) - box(6, 8, 12, 12) - box(32, 8, 12, 12)
    pattern = [
        (0, 0, 54, 2, 3, 2),
        (0, 32, 54, 2, 3, 2),
        (0, 2, 2, 30, 2, 3),
        (50, 2, 4, 30, 2, 3),
        (2, 2, 48, 2, 3, 2),
        (2, 28, 48, 4, 3, 2),
    ]
    for j in (1, 2):
        x = 2 + (j - 1) * 24
        l = x + 2 * j
        pattern.extend(
            (
                (x, 4, 2 * j, 24, 2, 3),
                (l + 18, 4, 6 - 2 * j, 24, 2, 3),
                (l, 4, 18, 2, 3, 2),
                (l, 24, 18, 4, 3, 2),
                (l, 6, 2, 18, 2, 3),
                (l + 14, 6, 4, 18, 2, 3),
                (l + 2, 6, 12, 2, 3, 2),
                (l + 2, 20, 12, 4, 3, 2),
            )
        )
    need(verify(mask(F), 2, 3, tuple(pattern)) and paint(pattern) == F)
    boxes = [
        (i, k, w, h)
        for x, y, W, H, w, h in pattern
        for i in range(x, x + W, w)
        for k in range(y, y + H, h)
    ]
    skeleton = sides(boxes)
    bd = boundary(F)
    parts = _boundary_parts(F)
    known = []
    for d in (2, 3):
        f = extend(skeleton, {(0, 0): ()}, d)
        need(f is not None)
        known.append({p: f[p] for p in bd})
    fa, fb = known
    turns = [{fb[p] for p in part[1]} for part in parts]
    need(turns[0] == {(), ((1, 1),)})
    for j in (1, 2):
        residues = (2, 2, 2, 2 * j % 3, 2, 2, 2)
        word = tuple((1 - i % 2, v) for i, v in enumerate(residues))
        need(turns[j] == {word})
        need(all(fa[p] == () for p in parts[j][1]))
        for group in turns[:j]:
            need(all(len(plus(inverse(e, 3), word, 3)) == 7 for e in group))
    attempts = 0
    for choice in _assignments(parts, 3, 2, _tests(F, parts)):
        attempts += 1
        if choice == fb:
            break
    else:
        raise ArithmeticError("missing branched assignment")
    redone = solve(F, 2, 3, (fa, fb))
    need(redone is not None)
    need(paint(tuple((x, y, w, h, w, h) for x, y, w, h in redone)) == F)
    print("branching assignment", attempts, "tiles", len(redone), flush=True)


def main():
    counters = Counter()
    for d, h, t in product(range(2, 6), range(1, 4), (4, 5, 7, 10)):
        if gcd(d, h) == 1:
            check_layers(d, h, t, 111 * d + 7 * h + t, counters)
    print("physical checks", dict(counters), flush=True)
    counters.clear()
    decisions(counters)
    print("direct cover", dict(counters), flush=True)
    large()
    branch()


if __name__ == "__main__":
    main()
