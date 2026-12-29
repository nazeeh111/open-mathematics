"""Separate note. A three-grid lower bound for the two-period family."""
from itertools import product

from cyclic import Grid, normalized, verify_grids


def construction(r, s, u, v, d, i, j):
    """Reduced board, count and three actual grids, no expansion."""
    if (any(type(z) is not int for z in (r, s, u, v, d, i, j))
            or not (0 < r < u and 0 < s < v and d >= 1 and i >= 0 and j >= 0)):
        raise ValueError("expected 0 < r < u, 0 < s < v, d >= 1, i and j >= 0")
    if u < v:
        H, W, a, b, n, rotated = construction(s, r, v, u, d, j, i)
        boxes = tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in rotated)
        return W, H, a, b, n, boxes
    a = u * v - r * s
    b = d * a + 1
    p = a * b
    W = (i + 1) * p - (b - 1) * u + r * b
    H = (j + 1) * p - (b - 1) * v + s * b
    bottom = H - s * b
    grids = (Grid(0, 0, b, a, i * a + r, bottom // a),
             Grid((i * a + r) * b, 0, a, b, b - d * u, (j + 1) * a - v),
             Grid(0, bottom, a, b, (W - r) // a, s))
    return W, H, a, b, W * H // p - v + 1, grids


def lower_grids(A, B, side1, side2, n):
    """Return a positive certificate or None. An absent certificate proves nothing."""
    original = A, B, side1, side2, n
    W, H, a, b, _ = normalized(*original)
    a, b = sorted((a, b))
    if a < 2 or b % a != 1:
        return None
    r, s, u, v = W % a, H % a, W % b, H % b
    if not (0 < r < u and 0 < s < v and u * v == a + r * s):
        return None
    p = a * b
    w, h, _, _, count, grids = construction(r, s, u, v, (b-1) // a, W // p, H // p)
    if n > count:
        return None
    if (w, h) != (W, H) or not verify_grids(*original, grids):
        raise ArithmeticError("three-grid witness is inconsistent with original input")
    return grids


def check(args):
    W, H, a, b, n, boxes = construction(*args)
    r, s, u, v, d, i, j = args
    assert W % a == r and W % b == u and H % a == s and H % b == v
    assert a * b * (n + min(u, v) - 1) + u * v == W * H
    assert sum(g.rows * g.columns for g in boxes) == n
    assert verify_grids(W, H, a, b, n, boxes)
    assert not verify_grids(W, H, a, b, n + 1, boxes)
    assert verify_grids(3*W + 2, 3*H + 1, 3*b, 3*a, n, boxes)
    assert lower_grids(W, H, a, b, n) == boxes
    assert lower_grids(W, H, a, b, n + 1) is None
    assert lower_grids(3*W + 2, 3*H + 1, 3*b, 3*a, n) == boxes
    return n


if __name__ == "__main__":
    opening = (2, 2, 7, 7, 2, 1, 1)
    assert check(opening) == 14631
    print("opening", construction(*opening))
    assert lower_grids(7742, 7742, 45, 91, 14630)
    assert lower_grids(7742, 7742, 45, 91, 14637) is None
    assert lower_grids(12, 18, 1, 7, 1) is None
    assert lower_grids(18, 18, 5, 7, 1) is None
    count = 0
    for u, v in product(range(2, 10), repeat=2):
        for r, s in product(range(1, u), range(1, v)):
            for d, i, j in ((1, 0, 0), (1, 1, 0), (3, 0, 1), (2, 1, 1),
                            (5, 1, 12), (7, 20, 2)):
                check((r, s, u, v, d, i, j))
                count += 1
    for u, v in ((2**512 + 17, 2**256), (2**256, 2**512 + 17)):
        check((2, 3, u, v, 2**130 + 1, 2**110, 1))
        count += 1
    print("regular and scaled inputs, with count and successor checked", count)
