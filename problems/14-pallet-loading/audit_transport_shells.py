"""Independent replay for nested shells with many possible path labels.

Run with Python 3.10 or newer. The geometry functions use integer lower
left corners. Axis 0 codes a horizontal step and 1 a vertical step.
"""

from array import array
from collections import Counter
from itertools import chain, pairwise, product


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def dimensions(d, q):
    p = d * (d + 1)
    return q * p + d + 2, q * p + d


def column(d, q):
    return (q + 1) * (d + 1), q * d * (d + 1) // 2


def layer_counts(d, q):
    require(d >= 3 and q >= 2 and q % 2 == 0)
    for choices in product(range(1, d), repeat=q // 2):
        yield tuple(chain.from_iterable((k, d - k) for k in choices))


def tiles(d, counts):
    """Fill the layers from the outside inward and finish at the gap."""
    q, h = len(counts), d + 1
    x = y = 0
    for left, k in zip(range(q, 0, -1), counts):
        width, height = dimensions(d, left)
        inner = height - d * h
        # Two full-height strips.
        for i in (x, x + width - h):
            for j in range(y, y + height, d):
                yield i, j, h, d
        x += h
        # The central panel has d rows split between the two ends.
        for r in range(d):
            j = y + r * h + (inner if r >= k else 0)
            for i in range(x, x + width - 2 * h, d):
                yield i, j, d, h
        y += k * h
        if left == 1:
            yield x, y, h, d
            first = x + h + 1
        else:
            first = x + dimensions(d, left - 1)[0]
        # The extra d-2 strips to the right leave a multiple of d in width.
        for i in range(first, x + width - 2 * h, h):
            for j in range(y, y + inner, d):
                yield i, j, h, d


def board(d, counts):
    """Return the actual boxes and the tile index covering each cell."""
    q, z = len(counts[0]), len(counts)
    w, height = dimensions(d, q)
    width, h = z * w, d + 1
    rows = [array("I", [0]) * width for _ in range(height)]
    boxes = [None]
    gaps = set()
    u, v = column(d, q)
    for block, ks in enumerate(counts):
        require(len(ks) == q and all(0 < k < d for k in ks))
        offset = block * w
        gaps.update((offset + u, v + j) for j in range(d))
        for x, y, a, b in tiles(d, ks):
            x += offset
            require((a, b) in ((d, h), (h, d)))
            require(offset <= x <= offset + w - a and 0 <= y <= height - b)
            boxes.append((x, y, a, b))
            for j in range(y, y + b):
                row = rows[j]
                for i in range(x, x + a):
                    require(not row[i], "overlap", i, j)
                    row[i] = len(boxes) - 1
    require(
        {
            (i, j)
            for j, row in enumerate(rows)
            for i, owner in enumerate(row)
            if not owner
        }
        == gaps
    )
    require(width * height - z * d == (len(boxes) - 1) * d * h)
    return boxes, rows


def edge_steps(rows, path):
    """Read directions one unit at a time, rejecting any tile crossing."""
    height, width = len(rows), len(rows[0])

    def owner(x, y):
        if 0 <= x < width and 0 <= y < height:
            return rows[y][x]
        return 0

    for (x, y), (u, v) in pairwise(path):
        require(0 <= u <= width and 0 <= v <= height and (u == x or v == y))
        while (x, y) != (u, v):
            dx, dy = (u > x) - (u < x), (v > y) - (v < y)
            i, j = min(x, x + dx), min(y, y + dy)
            f, g = owner(i, j), owner(i - abs(dy), j - abs(dx))
            require(f != g or not f, "crosses interior", x, y, dx, dy)
            yield (0, dx) if dx else (1, dy)
            x, y = x + dx, y + dy


def label(d, steps):
    """Reduce in the free product of two groups of order d."""
    word = []
    for axis, length in steps:
        if word and word[-1][0] == axis:
            length += word.pop()[1]
        if length % d:
            word.append((axis, length % d))
    return tuple(word)


def inspection_path(d, q, block, boxes, rows, right):
    """Start on the pallet bottom and detour up either side of each tile."""
    x, top = column(d, q)
    x += block * dimensions(d, q)[0]
    y = 0
    path = [(0, 0), (x, 0)]
    while y < top:
        index = rows[y][x]
        if index and index == rows[y][x - 1]:
            i, j, a, b = boxes[index]
            require(j == y and y + b <= top)
            side = i + a if right else i
            path.extend(((side, y), (side, y + b), (x, y + b)))
            y += b
        else:
            y += 1
            path.append((x, y))
    return path


def verify(d, counts, stats):
    q = len(counts[0])
    w, _height = dimensions(d, q)
    boxes, rows = board(d, counts)
    stats["boards"] += 1
    stats["physical tiles"] += len(boxes) - 1
    signatures = []
    for block, ks in enumerate(counts):
        x, y = column(d, q)
        x += block * w
        path = [(0, 0), (block * w, 0)]
        for k in ks:
            i, j = path[-1]
            i += d + 1
            path.extend(((i, j), (i, j + k * (d + 1))))
        path.append((path[-1][0] + d + 1, path[-1][1]))
        require(path[-1] == (x, y))
        small = [(x, y + 1), (x + 1, y + 1), (x + 1, y), (x, y)]
        endpoints = set()
        loops = set()
        for probe in (
            path,
            inspection_path(d, q, block, boxes, rows, False),
            inspection_path(d, q, block, boxes, rows, True),
        ):
            open_steps = list(edge_steps(rows, probe))
            closed_steps = list(edge_steps(rows, probe + small + probe[-2::-1]))
            endpoints.add(tuple(label(m, open_steps) for m in (d, d + 1)))
            loops.add(tuple(label(m, closed_steps) for m in (d, d + 1)))
            stats["physical unit steps"] += len(open_steps) + len(closed_steps)
        require(len(endpoints) == len(loops) == 1, "inconsistent detours")
        end, loop = endpoints.pop(), loops.pop()
        # Remove the known translation along the bottom of preceding boards.
        undo = [(0, -block * w)]
        target = [(0, 1)]
        for k in ks:
            target.extend(((1, k), (0, 1)))
        require(label(d, undo + list(end[0])) == tuple(target))
        unshifted = label(d, undo + list(loop[0]) + [(0, block * w)])
        require(unshifted[: len(target)] == tuple(target))
        require(len(unshifted) == 2 * len(target) + 3)
        signatures.append(loop[0])
        stats["fixed loop probes"] += 1
    return tuple(signatures)


def main():
    stats = Counter()
    for d, q, z in (
        (3, 2, 1),
        (3, 4, 1),
        (3, 6, 2),
        (3, 8, 1),
        (4, 4, 2),
        (5, 6, 1),
        (7, 4, 1),
        (8, 2, 2),
    ):
        width, height = dimensions(d, q)
        words = set()
        for choices in product(layer_counts(d, q), repeat=z):
            words.add(verify(d, choices, stats))
        require(len(words) == (d - 1) ** (z * q // 2))
        print(
            f"d={d}, q={q}, z={z} | {z * width} by {height} | "
            f"{z * d} vacancies | {len(words)} loop signatures"
        )
    print(dict(stats))


if __name__ == "__main__":
    main()
