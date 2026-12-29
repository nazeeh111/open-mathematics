"""Small exact-cover check independent of the width count and staircase reader.

This uses the two-residue normal form, the support of image 00 and the
orientation-specific images. It does not use slots, the row test, the
threshold or any cap on the number of 00 blocks. All valid point labels
and all legal pairs of horizontal and vertical intervals are included.
"""

from itertools import pairwise, product
from math import gcd


def intervals(wall, a, b, k):
    """First coordinate of an a by b tile, a b by a grid, or a vacancy."""
    A = pow(a, -1, b)
    D = b - A
    T = a * D + 1
    X = (wall - T) // a
    # Every retained endpoint is a*u + flag*T with 0<=u<=X.
    # Further map u to the greatest retained predecessor in the list below.
    # The map is periodic with increment b, so a surviving reversed segment
    # [a*u+T,a*(u+b)) still has length S-1. The forward segment has length T.
    # The walls and vacancy endpoints are fixed. A unit step either vanishes
    # or goes to a pair of consecutive retained coordinates.
    labels = sorted(x for i in range(k + 1) for x in range(i * A % b, X + 1, b))
    axis = sorted(a * u + f * T for u in labels for f in (0, 1))
    assert axis[0] == 0 and axis[-1] == wall and len(axis) == len(set(axis))
    idx = {v: j for j, v in enumerate(axis)}
    V = [
        (idx[a * u + f * T], idx[a * v + f * T])
        for u, v in pairwise(labels)
        for f in (0, 1)
    ]
    H = [(idx[a * u], idx[a * u + T]) for u in labels]
    H.extend((idx[a * u + T], idx[a * (u + b)]) for u in labels if u + b <= X)
    holes = [(idx[a * (c + D)], idx[a * c + T]) for c in labels if c % b and c + D <= X]
    return axis, (holes, H, V)


def exact(W, H, a, b, k, limit=60000):
    """Find one normalized cover, or exhaust the finite search."""
    assert (
        gcd(a, b) == 1
        and 0 < k < min(a, b) - 1
        and (W % a, H % a) == (1, k)
        and (W % b, H % b) == (k, 1)
    )
    xs, X = intervals(W, a, b, k)
    ys, Y = intervals(H, b, a, k)
    rows = len(ys) - 1
    length = (len(xs) - 1) * rows
    cover = [0] * (length + 2 * k)
    choices = []
    occupied = []
    for typ, (xx, yy) in enumerate(zip(X, Y, strict=True)):
        for (l, r), (d, u) in product(xx, yy):
            entries = [i * rows + j for i in range(l, r) for j in range(d, u)]
            if typ == 0:
                entries.extend((length + xs[l] % b, length + k + ys[d] % a))
            for entry in entries:
                cover[entry] |= 1 << len(choices)
            occupied.append(sum(1 << entry for entry in entries))
            choices.append((xs[l], ys[d], xs[r] - xs[l], ys[u] - ys[d]))
    conflict = []
    for mask in occupied:
        other = 0
        while mask:
            bit = mask & -mask
            mask -= bit
            other |= cover[bit.bit_length() - 1]
        conflict.append(other)
    path = []
    nodes = 0

    def visit(todo, allow):
        nonlocal nodes
        nodes += 1
        if nodes > limit:
            raise TimeoutError("no decision before the search limit")
        old = len(path)
        while todo:
            m = todo
            best = len(choices) + 1
            while m:
                t = m & -m
                m -= t
                here = allow & cover[t.bit_length() - 1]
                size = here.bit_count()
                if size < best:
                    best = size
                    options = here
                    if best <= 1:
                        break
            if best == 1:
                i = options.bit_length() - 1
                path.append(i)
                todo ^= occupied[i]
                allow &= ~conflict[i]
                continue
            while options:
                bit = options & -options
                options -= bit
                i = bit.bit_length() - 1
                path.append(i)
                if visit(todo ^ occupied[i], allow & ~conflict[i]):
                    return True
                path.pop()
            del path[old:]
            return False
        return True

    ok = visit((1 << len(cover)) - 1, (1 << len(choices)) - 1)
    if not ok:
        return None, nodes
    grid = [choices[i] for i in path]
    area = 0
    for j, (x, y, w, h) in enumerate(grid):
        assert 0 <= x < x + w <= W and 0 <= y < y + h <= H
        assert (w, h) == (1, 1) or (w % a, h % b) == (0, 0) or (w % b, h % a) == (0, 0)
        for l, d, u, v in grid[:j]:
            assert l + u <= x or x + w <= l or d + v <= y or y + h <= d
        area += w * h
    assert area == W * H and sum(w == h == 1 for x, y, w, h in grid) == k
    return grid, nodes


if __name__ == "__main__":
    for board in [
        (211, 109, 7, 9, 4),
        (101, 78, 5, 7, 3),
        (66, 78, 5, 7, 3),
        (134, 151, 7, 10, 4),
    ]:
        result, nodes = exact(*board)
        assert bool(result) == (board[0] == 101)
        print(board, "attained", bool(result), "nodes", nodes, flush=True)
