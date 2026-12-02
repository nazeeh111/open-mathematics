#!/usr/bin/env python3
"""Exact straight-line drawings from bounded-width rooted tree partitions."""
from fractions import Fraction
from itertools import combinations, product


def tree_partition_points(bag_sizes, branching, width):
    """Map (host word, 1-based slot) to a planar point with rational coordinates.

    Host words are tuples of child indices in 1..branching. The empty word
    is the root and every other word must have its parent in bag_sizes.
    """
    if branching < 0 or width < 1 or () not in bag_sizes:
        raise ValueError("A rooted host, nonnegative branching, and positive width are required")
    ratio = Fraction(1, 8 * (branching + 1))
    centers = {(): (Fraction(0), Fraction(0))}
    points = {}
    for word in sorted(bag_sizes, key=len):
        if not 0 <= bag_sizes[word] <= width:
            raise ValueError("Bag size exceeds width")
        depth = len(word)
        scale = ratio ** depth
        if word:
            child = word[-1]
            if word[:-1] not in centers or not 1 <= child <= branching:
                raise ValueError("Invalid host word")
            x, y = centers[word[:-1]]
            parent_scale = scale / ratio
            centers[word] = x + parent_scale, y + child * parent_scale
        x, y = centers[word]
        for slot in range(1, bag_sizes[word] + 1):
            z = Fraction(slot, 16 * (width + 1))
            points[word, slot] = x + scale * z, y - scale * z * z
    return points


def full_edges(bag_sizes):
    """Yield all permissible edges inside bags and between neighboring bags."""
    for word, size in bag_sizes.items():
        vertices = [(word, slot) for slot in range(1, size + 1)]
        yield from combinations(vertices, 2)
        if word:
            parent = [(word[:-1], slot) for slot in range(1, bag_sizes[word[:-1]] + 1)]
            yield from product(parent, vertices)


def difference(a, b):
    return a[0] - b[0], a[1] - b[1]


def expected_palette(branching, width):
    ratio = Fraction(1, 8 * (branching + 1))
    slots = [Fraction(slot, 16 * (width + 1)) for slot in range(1, width + 1)]
    palette = {-(z + t) for z, t in combinations(slots, 2)}
    for child in range(1, branching + 1):
        for z, t in product(slots, repeat=2):
            dx = 1 + ratio * t - z
            dy = child - ratio * t * t + z * z
            assert dx > 0 and dy > 0
            palette.add(dy / dx)
    return palette


def verify(bag_sizes, branching, width):
    points = tree_partition_points(bag_sizes, branching, width)
    assert len(set(points.values())) == len(points)
    slopes = set()
    count = 0
    for a, b in full_edges(bag_sizes):
        count += 1
        p, q = points[a], points[b]
        dx, dy = difference(q, p)
        slopes.add(dy / dx if dx else None)
        axis = 0 if dx else 1
        lower, upper = sorted((p[axis], q[axis]))
        for c, r in points.items():
            if c == a or c == b or not lower < r[axis] < upper:
                continue
            rx, ry = difference(r, p)
            assert dx * ry != dy * rx, (a, b, c, p, q, r)
    palette = expected_palette(branching, width)
    assert slopes <= palette
    assert len(palette) <= branching * width * width + max(0, 2 * width - 3)
    print(f"{len(points)} vertices, {count} edges, {len(slopes)} slopes")


if __name__ == "__main__":
    anchor = tree_partition_points({(): 0, (2,): 1}, 2, 3)
    assert anchor[(2,), 1] == (1 + Fraction(1, 1536), 2 - Fraction(1, 98304))
    binary = {word: 3 for depth in range(4) for word in product((1, 2), repeat=depth)}
    verify(binary, 2, 3)
    verify({(1,) * depth: 2 + depth % 3 for depth in range(7)}, 1, 4)
    verify({(): 4, (1,): 2, (3,): 1, (1, 2): 4, (1, 2, 3): 2, (3, 1): 3}, 3, 4)
    verify({(): 1, (1,): 1, (2,): 1, (1, 1): 1, (2, 2): 1}, 2, 1)
    verify({(): 5}, 0, 5)
    verify({(): 9, (1,): 9, (2,): 9}, 2, 9)
