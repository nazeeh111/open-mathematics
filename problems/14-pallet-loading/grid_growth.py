"""Four-grid loss bounds and an eleven-grid packing for the sharp family.

All lengths are in original integer units, with coprime tile sides 2 <= a < b.
Each grid is (left, bottom, tile width, tile height, columns, rows).
The reader checks physical rectangles and counts without using the formulas.
"""
from itertools import combinations
from math import gcd
from typing import NamedTuple


class Packing(NamedTuple):
    count: int
    grids: tuple


def _positive(*data):
    return all(type(x) is int and x > 0 for x in data)


def read(W, H, a, b, grids, limit=4):
    """Count tiles in at most limit separated filled grids or raise ValueError."""
    if (not _positive(W, H, a, b, limit) or type(grids) not in (list, tuple)
            or not 1 <= len(grids) <= limit):
        raise ValueError("invalid dimensions, grid count or record container")
    boxes = []
    total = 0
    for record in grids:
        if type(record) is not tuple or len(record) != 6:
            raise ValueError("invalid grid record")
        x, y, u, v, c, r = record
        if (not _positive(u, v, c, r) or (u, v) not in ((a, b), (b, a))
                or type(x) is not int or type(y) is not int or min(x, y) < 0):
            raise ValueError("invalid origin, tile or multiplicity")
        X, Y = x + c*u, y + r*v
        if X > W or Y > H:
            raise ValueError("outside board")
        boxes.append((x, y, X, Y))
        total += c*r
    for (x, y, X, Y), (s, t, S, T) in combinations(boxes, 2):
        if max(x, s) < min(X, S) and max(y, t) < min(Y, T):
            raise ValueError("grids overlap")
    return total


def _corner(W, H, u, v, x, y, i, j):
    """Saturate the four outer dimensions, omitting empty grids."""
    left, right = (W-v*x)//u, (W-v*y)//u
    bottom, top = (H-v*j)//u, (H-v*i)//u
    plan = ((0, 0, u, v, left, i), (W-v*x, 0, v, u, x, bottom),
            (0, H-u*top, v, u, y, top), (W-u*right, H-v*j, u, v, right, j))
    grids = tuple(g for g in plan if g[4] and g[5])
    return Packing(read(W, H, u, v, grids), grids)


def guarantee(W, H, a, b):
    """Return the long-side bar upper bound and a construction within 2*a-3."""
    if (not _positive(W, H, a, b) or not 2 <= a < b or gcd(a, b) != 1
            or min(W, H) < 2*a*b):
        raise ValueError("require coprime 2 <= a < b and W,H >= 2ab")
    r, s = W % b, H % b
    if r+s <= b:
        u, v, X, Y = a, b, r, s
    else:
        c, e = b-r, b-s
        u, v, X, Y = b, a, c+(W-c) % a, e+(H-e) % a
    upper = (W*H-min(r*s, (b-r)*(b-s)))//(a*b)
    M, N = (W-X)//v, (H-Y)//v
    inv = pow(v, -1, u)
    x0, x1, y0, y1 = (k*inv % u for k in (W, -X, H, -Y))
    first = _corner(W, H, u, v, M-x1, x1, N-y0, y0)
    second = _corner(W, H, u, v, x0, M-x0, N-y1, y1)
    return upper, max(first, second)


def board(a, P, Q):
    """Dimensions in the exact family. The first two are the walls."""
    if not _positive(a, P, Q) or a < 2 or min(P, Q) < 3:
        raise ValueError("expected a >= 2 and P,Q >= 3")
    b = 3*a*a+1
    return P*a*b-a-b, Q*a*b-a-b, a, b


def four(a, P, Q):
    """An optimal four-grid packing on board(a, P, Q)."""
    W, H, a, b = board(a, P, Q)
    if P < Q:
        count, other = four(a, Q, P)
        return Packing(count, tuple((y, x, v, u, r, c) for x, y, u, v, c, r in other))
    if Q < a:
        x, i = 3*a-1, (Q-1)*b-1
    else:
        x, i = b-3*a-2, b-1
    return _corner(W, H, b, a, x, P*b-3*a-3-x, i, Q*b-3*a-3-i)


def eleven(a, P, Q):
    """An unrestricted optimum on board(a, P, Q) for P,Q >= 4."""
    W, H, a, b = board(a, P, Q)
    if min(P, Q) < 4:
        raise ValueError("the eleven-grid construction requires P,Q >= 4")
    A, C = a*((P-2)*b-1), a*((Q-2)*b-1)
    B = b*(2*a-1)
    plan = []

    def put(x, y, w, h, u, v):
        if w % u or h % v:
            raise ArithmeticError("incomplete grid")
        plan.append((x, y, u, v, w//u, h//v))

    def panel(x, y, w, h, s, t):
        left = bottom = t*(s-1)
        right, top = w-left-t, h-bottom-t
        put(x, y, left+t, bottom, s, t)
        put(x+left+t, y, right, bottom+t, t, s)
        put(x+left, y+bottom+t, right+t, top, s, t)
        put(x, y+bottom, left, top+t, t, s)
        return x+left, y+bottom

    panel(0, 0, A, C, b, a)
    put(A, 0, B, C, b, a)
    put(0, C, A, B, a, b)
    x, y = panel(A, C, B, B, a, b)
    put(x, y, b, b-1, b, a)
    grids = tuple(plan)
    return Packing(read(W, H, a, b, grids, 11), grids)
