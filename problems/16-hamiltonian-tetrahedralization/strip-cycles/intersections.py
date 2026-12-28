"""Exact pairwise intersection test, independent of the construction.

The vertices of an intersection of two tetrahedra are obtained by clipping
edges of either tetrahedron against the four closed half-spaces of the
other. At each such vertex at least three independent defining planes are
tight, two from the same tetrahedron. This also covers flat intersections.
On an edge of a simplex the allowed common face consists exactly of the
convex hull of the common endpoints of that edge.
"""

import json
import sys
from itertools import combinations


def plane(a, b, c, inside):
    """Inward integer support, with value zero on the specified triangle."""
    x, y, z = [u - v for u, v in zip(b, a)]
    i, j, k = [u - v for u, v in zip(c, a)]
    A, B, C = y * k - z * j, z * i - x * k, x * j - y * i
    D = -sum(u * v for u, v in zip((A, B, C), a))
    h = A * inside[0] + B * inside[1] + C * inside[2] + D
    if not h:
        raise ValueError("flat tetrahedron")
    return (A, B, C, D) if h > 0 else (-A, -B, -C, -D)


def table(points, cell):
    """For each point, the four signed inward values for this tetrahedron."""
    faces = [plane(*(points[j] for j in cell if j != i), points[i]) for i in cell]
    return [
        tuple(a * x + b * y + c * z + d for a, b, c, d in faces) for x, y, z in points
    ]


def clip(left, right):
    """Return the closed interval of allowed edge parameters or None.

    Both bounds are pairs (integer numerator, positive denominator).
    """
    low, den_low, high, den_high = 0, 1, 1, 1
    for u, v in zip(left, right):
        if u < 0:
            if v < 0:
                return None
            # t >= -u / (v-u)
            if -u * den_low > low * (v - u):
                low, den_low = -u, v - u
        elif v < 0:
            # t <= u / (u-v)
            if u * den_high < high * (u - v):
                high, den_high = u, u - v
    if low * den_high > high * den_low:
        return None
    return low, den_low, high, den_high


def check_edges(cell, target, values):
    for u, v in combinations(cell, 2):
        if u in target and v in target:
            continue
        interval = clip(values[u], values[v])
        if interval is None:
            continue
        low, den_low, high, _ = interval
        if u in target and high == 0:
            continue
        if v in target and low == den_low:
            continue
        raise ValueError(f"improper contact of edge {u, v} with cell {target}")


def check_pairs(points, cells):
    if any(len(p) != 3 or any(type(x) is not int for x in p) for p in points):
        raise ValueError("integer triples required")
    if any(
        len(t) != 4
        or len(set(t)) != 4
        or any(type(i) is not int or not 0 <= i < len(points) for i in t)
        for t in cells
    ):
        raise ValueError("invalid tetrahedron")
    if len({tuple(sorted(t)) for t in cells}) != len(cells):
        raise ValueError("duplicate tetrahedron")
    values = [table(points, t) for t in cells]
    count = 0
    for i, j in combinations(range(len(cells)), 2):
        check_edges(cells[i], cells[j], values[j])
        check_edges(cells[j], cells[i], values[i])
        count += 1
    return count


def controls():
    base = [(0, 0, 0), (6, 0, 0), (0, 6, 0), (0, 0, 6)]
    # Correct common triangular face.
    check_pairs(base + [(0, 0, -2)], [(0, 1, 2, 3), (0, 1, 2, 4)])
    # Interior overlap, an edge cutting the first tetrahedron, and an
    # unlabelled point contact in the relative interior of a triangle.
    for extra, second in [
        ([(1, 1, 1)], (0, 1, 2, 4)),
        ([(-1, 1, 1), (9, 1, 1), (-1, 10, 1), (-1, 1, 10)], (4, 5, 6, 7)),
        ([(1, 1, 0), (1, 1, -1), (3, 1, -1), (1, 3, -1)], (4, 5, 6, 7)),
    ]:
        try:
            check_pairs(base + extra, [(0, 1, 2, 3), second])
        except ValueError as failure:
            if "improper contact" not in str(failure):
                raise
        else:
            raise ValueError("invalid contact accepted")


if __name__ == "__main__":
    controls()
    if "--test" in sys.argv:
        print("One common-face control passed and three improper contacts rejected.")
    else:
        data = json.load(sys.stdin)
        print(
            json.dumps([check_pairs(data["vertices"], mesh) for mesh in data["meshes"]])
        )
