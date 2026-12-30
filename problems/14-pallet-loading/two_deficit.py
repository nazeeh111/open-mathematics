"""Packing with two units left after normalization. Python 3.10+.

The public call two_deficit(A, B, u, v, n) accepts exactly five positive
integers. It returns None on a negative instance and a list of grids on a
positive one. An input outside the promise raises ValueError.
"""

from math import gcd
from typing import NamedTuple


class Grid(NamedTuple):
    """An array of nx by ny tiles of width w and height h."""

    x: int
    y: int
    w: int
    h: int
    nx: int
    ny: int

    @property
    def right(self):
        return self.x + self.w * self.nx

    @property
    def top(self):
        return self.y + self.h * self.ny

    def transpose(self):
        return Grid(self.y, self.x, self.h, self.w, self.ny, self.nx)

    def scale(self, g):
        return Grid(g * self.x, g * self.y, g * self.w, g * self.h,
                    self.nx, self.ny)


def check(A, B, u, v, n, grids):
    """Verify an ordinary packing supplied as a list or tuple of Grid records."""
    if any(type(z) is not int or z < 1 for z in (A, B, u, v, n)):
        return False
    if type(grids) is not list and type(grids) is not tuple:
        return False
    if len(grids) > 11:
        return False
    count = 0
    for i, g in enumerate(grids):
        if type(g) is not Grid or len(g) != 6 or not all(type(k) is int for k in g):
            return False
        if ((g.w, g.h) not in {(u, v), (v, u)} or min(g.nx, g.ny) < 1
                or min(g.x, g.y) < 0 or g.right > A or g.top > B):
            return False
        for h in grids[:i]:
            if (g.right > h.x and h.right > g.x
                    and g.top > h.y and h.top > g.y):
                return False
        count += g.nx * g.ny
    return count == n


def _fill(W, a, b):
    """A representation W = u + v with a | u, b | v and u minimal."""
    u = a * ((W * pow(a, -1, b)) % b) if b > 1 else 0
    if u > W:
        return None
    return u, W - u


def _box(x, y, W, H, a, b):
    """Use one or two grids, where one length can be a multiple of ab."""
    if W == 0 or H == 0:
        return []
    assert W > 0 and H > 0
    for w, h in ((a, b), (b, a)):
        if W % w == H % h == 0:
            return [Grid(x, y, w, h, W // w, H // h)]
    if H % (a * b) == 0:
        u, v = _fill(W, a, b)
        return [Grid(x, y, a, b, u // a, H // b),
                Grid(x + u, y, b, a, v // b, H // a)]
    assert W % (a * b) == 0
    return [g.transpose() for g in _box(y, x, H, W, a, b)]


def _arms(W, H, x, y, r, s, a, b):
    return (_box(0, 0, x + r, y, a, b)
            + _box(x + r, 0, W - x - r, y + s, a, b)
            + _box(x, y + s, W - x, H - y - s, a, b)
            + _box(0, y, x, H - y, a, b))


def _core(t, a, b, x=0, y=0, flip=False):
    """Nine rectangular regions in seven grids, central width 3t+1."""
    W, H = 3 * t + 1, 3 * t + 2
    boxes = [(i * t, i * (t + 1), t + 1, t) for i in range(3)]
    two = [(0, t, t, 2 * (t + 1)), (t, 2 * t + 1, t, t + 1)]
    boxes += two + [(W - u - w, H - v - h, w, h) for u, v, w, h in two]
    if flip:
        boxes = [(v, u, h, w) for u, v, w, h in boxes]
    return [g for u, v, w, h in boxes for g in _box(x + u, y + v, w, h, a, b)]


def _signs(W, H, m):
    for sign in (1, -1):
        r, s = (sign * W) % m, (sign * H) % m
        if r * s == 2:
            yield sign, r, s


def _extend(gs, w, h, W, H, a, b):
    return gs + _box(w, 0, W - w, h, a, b) + _box(0, h, W, H - h, a, b)


def _small(W, H, a, b):
    """One tile length is 1 or 2."""
    if b <= 2:
        # Unit squares or dominoes. Form complete rows then shorten the last.
        if b == 2 and W % 2:
            return [g.transpose() for g in _small(H, W, a, b)]
        full, tail = divmod((W * H - 2) // b, W // b)
        return _box(0, 0, W, full, a, b) + _box(0, full, tail * b, 1, a, b)
    for sign, r, s in _signs(W, H, b):
        if r == 1:
            gs = _small(H, W, a, b)
            return None if gs is None else [g.transpose() for g in gs]
        if sign == 1:
            if H == 1 and a == 2:
                return None
            h = H if H % a == 0 else b + 1
            return (_box(0, 0, W - 2, h, a, b)
                    + _box(W - 2, 0, 2, h - 1, a, b)
                    + _box(0, h, W, H - h, a, b))
        P, Q = (W + 2) // b, (H + 1) // b
        if P < 2 or Q < 2:
            return None
        if a == 1:
            return _arms(W, H, b - 2, b - 1, 2, 1, a, b)
        if P == 2:
            return None
        if Q % 2:
            w, h = 3 * b - 2, 3 * b - 1
            gs = _core(b - 1, a, b)
        else:
            w, h = 4 * b - 2, 2 * b - 1
            gs = _arms(w, h, 2 * b - 2, b - 1, 2, 1, a, b)
        return _extend(gs, w, h, W, H, a, b)
    return None


def _pair(W, H, a, b, sa, sb):
    """The two residue products use signs sa and sb."""
    r, u = (sa * W) % a, (sb * W) % b
    p = a * b
    if sa != sb:
        if sa > 0:
            return _pair(W, H, b, a, sb, sa)
        if r == u:
            s = 2 // r
            N, M = (a * ((t * pow(a, -1, b)) % b) for t in (r, s))
            D, C = N - r, M - s
            w, h = N + D, M + C
            if W < w or H < h:
                return None
            gs = _arms(w, h, D, C, r, s, a, b)
        else:
            if r == 1:
                gs = _pair(H, W, a, b, sa, sb)
                return None if gs is None else [g.transpose() for g in gs]
            N = a * pow(a, -1, b)
            w, h = 3 * N - 2, 3 * N - 1
            if W < w or H < h:
                return None
            gs = _core(N - 1, a, b)
    elif r == u:
        s = 2 // r
        w, h = 2 * p + sa * r, 2 * p + sa * s
        if W < w or H < h:
            return None
        # Keep the left and bottom margins. Enlarge the other two by periods.
        return _arms(W, H, (w - r) // 2, (h - s) // 2, r, s, a, b)
    else:
        if r == 1:
            return _pair(W, H, b, a, sb, sa)
        N = a * ((sa * pow(a, -1, b)) % b)
        D = N - sa
        if max(2 * N, 2 * D) > p:
            gs = _pair(H, W, b, a, sb, sa)
            return None if gs is None else [g.transpose() for g in gs]
        w, h = 2 * p - N + 2 * sa, 2 * p + N + sa
        if W < w or H < h:
            return None
        x, y = p - 2 * D, p - D
        gs = _core(min(N, D), a, b, x, y, sa < 0)
        # Keep the core fixed. The right and top arms absorb all extra periods.
        return gs + _arms(W, H, x, y, w - 2 * x, h - 2 * y, a, b)
    return _extend(gs, w, h, W, H, a, b)


def two_deficit(A, B, u, v, n):
    """Return at most 11 ordinary grids or None, under the area promise."""
    if any(type(z) is not int or z < 1 for z in (A, B, u, v, n)):
        raise ValueError("expected five positive integers")
    g = gcd(u, v)
    W, H = A // g, B // g
    a, b = sorted((u // g, v // g))
    if W * H != n * a * b + 2:
        raise ValueError("expected two units of normalized spare area")
    if a <= 2:
        gs = _small(W, H, a, b)
    else:
        gs = None
        for sa, _, _ in _signs(W, H, a):
            for sb, _, _ in _signs(W, H, b):
                gs = _pair(W, H, a, b, sa, sb)
                if gs is not None:
                    break
            if gs is not None:
                break
    if gs is not None:
        gs = [z.scale(g) for z in gs]
        if not check(A, B, u, v, n, gs):
            raise ArithmeticError("invalid grid construction")
    return gs


def horizontal_pair(W, H, a, b, x, y):
    """Use at most eight grids around (x,y), (x+1,y), or return None.

    Board and coprime sides are already normalized. Transpose the board
    and the output grids to use this for a vertical pair.
    """
    if any(type(z) is not int for z in (W, H, a, b, x, y)):
        raise ValueError("expected integers")
    if (not 0 <= x < W-1 or not 0 <= y < H or min(a, b) < 1
            or gcd(a, b) != 1 or W*H <= 2 or (W*H-2) % (a*b)):
        raise ValueError("expected coprime tile lengths and a legal pair")
    a, b = sorted((a, b))
    L, R = x, W-x-2
    D, U = y, H-y-1

    def sign(m):
        if L % m == R % m == D % m == U % m == 0:
            return 1
        if (L+2) % m == (R+2) % m == (D+1) % m == (U+1) % m == 0:
            return -1
        return 0

    if b <= 2:
        if b == 1 or H == 1:
            if L % b or R % b:
                return None
            return _arms(W, H, L, D, 2, 1, a, b)
        z = min(y-y%2, H-2)
        return (_box(0, 0, W, z, a, b)
                + _box(0, z+2, W, H-z-2, a, b)
                + _box(0, z, L, 2, a, b)
                + _box(x+2, z, R, 2, a, b)
                + _box(x, 2*z+1-y, 2, 1, a, b))
    if sign(b) == 0:
        return None
    if a >= 3:
        if sign(a) == 0 or min(L, R, D, U) == 0:
            return None
        return _arms(W, H, x, y, 2, 1, a, b)
    if a == 1:
        return _arms(W, H, x, y, 2, 1, a, b)
    if sign(b) == 1:
        if H == 1:
            return None
        z = b if H % 2 and D else 0
        h = H - H%2*b
        return (_box(0, z, L, h, a, b)
                + _box(L+2, z, R, h, a, b)
                + _box(L, z, 2, D-z, a, b)
                + _box(L, y+1, 2, z+h-(y+1), a, b)
                + _box(0, H-b if not z else 0, W, H-h, a, b))
    if min(L, R) < b:
        return None
    ox = oy = 0
    result = []

    def cut_height(below):
        nonlocal oy, D, U
        result.extend(_box(ox, oy if below else oy+D+U+1-b, L+R+2, b, a, b))
        if below:
            D -= b
            oy += b
        else:
            U -= b

    if H % 2 and L % 2:
        if H == 2*b-1:
            return None
        cut_height(D >= b)
        # D + U is now odd, so just one later height cut will be needed.
    if L % 2:
        result.extend(_box(ox, oy, b, D+U+1, a, b))
        ox += b
        L -= b
    if R % 2:
        result.extend(_box(ox+L+R+2-b, oy, b, D+U+1, a, b))
        R -= b
    if D % 2:
        cut_height(True)
    if U % 2:
        cut_height(False)
    for g in _arms(L+R+2, D+U+1, L, D, 2, 1, a, b):
        result.append(Grid(g.x+ox, g.y+oy, *g[2:]))
    return result
