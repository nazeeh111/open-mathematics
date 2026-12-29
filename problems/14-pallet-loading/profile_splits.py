"""Exact triangular-width packing routines for integer dimensions, Python 3.10+.

Use a<b. Horizontal tiles have size b by a. A Grid is specified by lower
left corner, one tile's dimensions, and the number of columns and rows.
All coordinates are in the original units. No loop enumerates the individual tiles.
"""
from dataclasses import dataclass
from itertools import combinations
from math import gcd
from typing import NamedTuple


class Grid(NamedTuple):
    x: int
    y: int
    width: int
    height: int
    columns: int
    rows: int


def _board(W, H, a, b):
    if not all(type(z) is int for z in (W, H, a, b)) or not 0 < a < b <= min(W, H):
        raise ValueError("expected integer 0 < a < b <= min(W,H)")


def _counts(k, l):
    if not all(type(z) is int and z >= 0 for z in (k, l)):
        raise ValueError("expected two nonnegative integer counts")


def verify(W, H, a, b, k, l, grids):
    """Check a positive certificate using only integer arithmetic and boxes."""
    _board(W, H, a, b)
    _counts(k, l)
    if not isinstance(grids, (tuple, list)) or len(grids) > 11:
        return False
    boxes = []
    for item in grids:
        if not isinstance(item, (tuple, list)) or len(item) != 6:
            return False
        if any(type(z) is not int for z in item):
            return False
        x, y, w, h, c, d = item
        if (w, h) not in ((a, b), (b, a)) or min(c, d) <= 0:
            return False
        right, top = x+c*w, y+d*h
        if x < 0 or y < 0 or right > W or top > H:
            return False
        boxes.append((x, y, right, top))
        if w == b:
            k -= c*d
        else:
            l -= c*d
    return k == l == 0 and all(
        x >= R or X >= r or y >= T or Y >= t
        for (x, y, r, t), (X, Y, R, T) in combinations(boxes, 2))


def _cross(u, v):
    return u[0]*v[1]-u[1]*v[0]


def _minus(u, v):
    return u[0]-v[0], u[1]-v[1]


def _upper(points):
    out = []
    for point in sorted(set(points)):
        while len(out) >= 2 and _cross(_minus(out[-1], out[-2]), _minus(point, out[-1])) >= 0:
            out.pop()
        out.append(point)
    return out


def hull(H, a, b, cap=None):
    """Upper vertices for bi+aj<=H and optional i<=cap.

    Euclidean floor-graph recursion as in the project's three.py.
    For each positive level substitute its first abscissa, reverse the
    order, and negate the abscissa. Remove affine parts in each step.
    """
    if H < 0 or min(a, b) <= 0 or (cap is not None and cap < 0):
        raise ValueError("invalid height profile")
    slope, offset, modulus, end = -b, H, a, H//b
    if cap is not None:
        end = min(end, cap)
    stack = []
    while True:
        A, slope = divmod(slope, modulus)
        B, offset = divmod(offset, modulus)
        top = (slope*end+offset)//modulus
        stack.append((A, B, end, top))
        if not top:
            break
        slope, offset, modulus, end = modulus, offset-top*modulus, slope, top-1
    vertices = []
    for A, B, end, top in reversed(stack):
        candidates = [(0, 0), (end, top)]+[(-y, top-x) for x, y in vertices]
        vertices = [(x, y+A*x+B) for x, y in _upper(candidates)]
    return tuple(vertices)


def _bezout(x, y):
    """Coefficients for the positive gcd."""
    u, v, s, t = 1, 0, 0, 1
    while y:
        q = x//y
        x, y = y, x-q*y
        u, s = s, u-q*s
        v, t = t, v-q*t
    return (u, v) if x > 0 else (-u, -v)


def _barycentric(triangle, n, x, y):
    A, B, C = triangle
    u, v, w = _minus(B, A), _minus(C, A), (x-n*A[0], y-n*A[1])
    D = _cross(u, v)
    s, t = _cross(w, v), _cross(u, w)
    return D, (n*D-s-t, s, t)


def _split_point(triangle, D):
    """Lattice point with all three barycentric weights <= 2/3."""
    A, B, C = triangle
    u, v = _minus(B, A), _minus(C, A)
    g = gcd(*u)
    if g > 1:
        w = (u[0]//g, u[1]//g)
    else:
        s, t = _bezout(*u)
        q = _cross((-t, s), v)//D
        w = (-t-q*u[0], s-q*u[1])
    z = A[0]+w[0], A[1]+w[1]
    _, weights = _barycentric(triangle, 1, *z)
    maximum = max(weights)
    if 3*maximum > 2*D:
        vertex = triangle[weights.index(maximum)]
        factor = -(-D//(3*(D-maximum)))
        z = tuple(a+factor*(b-a) for a, b in zip(vertex, z))
    return z


def decompose(H, a, b, n, x, y, cap=None):
    """Sum (x,y) of n height profiles as (i,j,multiplicity), or None."""
    if n <= 0 or min(x, y, H) < 0 or x*b+y*a > n*H:
        return None
    if cap is not None and x > n*cap:
        return None
    if x == 0 or y == 0:
        u, v = divmod(x+y, n)
        if (u+bool(v))*(b if x else a) > H:
            return None
        return tuple((d if x else 0, 0 if x else d, c)
                     for d, c in ((u, n-v), (u+1, v)) if c)
    chain = hull(H, a, b, cap)
    for left, right in zip(chain, chain[1:]+((chain[-1][0], 0),)):
        triangle = ((0, 0), right, left)
        D, weights = _barycentric(triangle, n, x, y)
        if D > 0 and min(weights) >= 0:
            break
    else:
        return None
    while any(w % D for w in weights):
        z = _split_point(triangle, D)
        for i in range(3):
            child = triangle[:i]+(z,)+triangle[i+1:]
            det, bary = _barycentric(child, n, x, y)
            if det > 0 and min(bary) >= 0:
                if 3*det > 2*D:
                    raise ArithmeticError("triangle did not shrink")
                triangle, D, weights = child, det, bary
                break
        else:
            raise ArithmeticError("point escaped subdivision")
    return tuple((*pt, w//D) for pt, w in zip(triangle, weights) if w)


def _dimensions(W, H, a, b):
    _board(W, H, a, b)
    P, R = W//b, W//a
    if any(R*i+P*j > P*R for i, j in hull(W, a, b)):
        raise ValueError("the width profile hull is not triangular")
    g = gcd(P, R)
    return g, P//g, R//g


def _vertical(a, b, x, y, columns, need):
    """Fill one rectangular band in row order, shortening its final row."""
    rows, last = divmod(need, columns)
    if rows:
        yield Grid(x, y, a, b, columns, rows)
    if last:
        yield Grid(x, y+rows*b, a, b, last, 1)


def _groups(a, b, profiles, p, r, y=0, limit=None):
    """Coalesce equal profiles and stop when the vertical quota is met."""
    grids, x = [], 0
    for i, j, c in profiles:
        if j:
            grids.append(Grid(x, y, b, a, c*p, j))
        take = i*c*r if limit is None else min(limit, i*c*r)
        grids.extend(_vertical(a, b, x, y+j*a, c*r, take))
        if limit is not None:
            limit -= take
        x += c*max(a*r, b*p)
    if limit:
        raise ArithmeticError("vertical shortfall")
    return tuple(grids)


@dataclass(frozen=True)
class Progression:
    a: int
    b: int
    g: int
    p: int
    r: int
    i: int
    j: int
    D: int

    @property
    def total(self):
        return self.g*(self.r*(self.i+self.p*self.D)+self.p*self.j)

    @property
    def size(self):
        return self.g*self.D+1

    def at(self, index):
        if type(index) is not int or not 0 <= index < self.size:
            raise IndexError(index)
        return self.g*self.p*self.j+self.p*self.r*index

    def grids(self, k):
        """Construct the optimal split with k horizontals, or return None."""
        _counts(k, 0)
        t, residue = divmod(k-self.at(0), self.p*self.r)
        if residue or not 0 <= t < self.size:
            return None
        h, q = divmod(t, self.g)
        profiles = [(self.i+self.p*(self.D-d), self.j+self.r*d, c)
                    for d, c in ((h, self.g-q), (h+1, q)) if c]
        return _groups(self.a, self.b, profiles, self.p, self.r)


def optimum(W, H, a, b):
    """Maximum total, sorted optimal horizontal counts, and grids."""
    g, p, r = _dimensions(W, H, a, b)
    values = [(r*i+p*j, i, j) for i, j in hull(H, a, b)]
    Z, i_max, j = max(values)
    i = min(u for z, u, v in values if z == Z)
    return Progression(a, b, g, p, r, i, j, (i_max-i)//p)


def sampled(W, H, a, b, k, l):
    """Exactly the all-scale sampled-table test, on triangular widths."""
    g, p, r = _dimensions(W, H, a, b)
    _counts(k, l)
    return (decompose(H, a, b, g*p, -(-l*p//r), k) is not None and
            decompose(H, a, b, g*r, l, -(-k*r//p)) is not None)


def _mode(P, R):
    m, extra = divmod(R, P)
    if extra <= 1:
        return m, extra
    if extra == P-1:
        return m+1, -1
    raise NotImplementedError("requires R mod P in {0,1,P-1} for arbitrary totals")


def _candidates(P, R, H, a, b, l):
    """Signed bounds on each profile's vertical count."""
    m, sign = _mode(P, R)
    if not sign:
        return (0,)
    if sign > 0:
        low, high = 0, l//R
    else:
        low, high = -(H//b), (-l)//R
    T = -((high-l)//m)
    t = max(low, l-m*T)
    d, h = abs(b-m*a), H % a
    z = (h-d*t)//a
    earlier = (h-a*(z+1))//d
    gain = m*((t-earlier+m-1)//m)
    return (t, earlier) if low <= earlier and gain <= P-2 else (t,)


def _narrow(W, H, a, b, k, l, t):
    """R=mP-1. One group needs no horizontal tiles above the common rows."""
    P, R = W//b, W//a
    m = (R+1)//P
    parts = decompose(H, a, b, P, -((t-l)//m), k, cap=-t)
    if parts is None:
        return None
    common = min(j for i, j, c in parts)
    grids = [Grid(0, 0, b, a, P, common)] if common else []
    x, shortened = 0, False
    for i, j, c in parts:
        columns = m*c
        if j > common:
            grids.append(Grid(x, common*a, b, a, c, j-common))
        elif not shortened:
            columns -= 1
            shortened = True
        take = min(l, i*columns)
        grids.extend(_vertical(a, b, x, j*a, columns, take))
        l -= take
        x += a*columns
    if l:
        raise ArithmeticError("vertical shortfall")
    return tuple(grids)


def _with_layers(W, H, a, b, k, l, t):
    P, R = W//b, W//a
    m, sign = _mode(P, R)
    if sign < 0:
        return _narrow(W, H, a, b, k, l, t)
    need = -((R*t-l)//m)
    parts = decompose(H-b*t, a, b, P, need, k)
    if parts is None:
        return None
    # Pull the common vertical levels into the bottom. Then at most
    # two of the three profile types can have any vertical tiles left.
    common = min(i for i, j, c in parts) if sign else 0
    levels = t+common
    bottom = min(l, R*levels)
    layers = tuple(_vertical(a, b, 0, 0, R, bottom))
    remaining = ((i-common, j, c) for i, j, c in parts)
    return layers+_groups(a, b, remaining, 1, m, levels*b, l-bottom)


def prescribed(W, H, a, b, k, l):
    """Exact on triangular widths if R mod P is 0, 1 or P-1. At the
    optimum, or when p divides k and r divides l, every triangular
    width is allowed. None certifies rejection.
    """
    _counts(k, l)
    profile = optimum(W, H, a, b)
    if k+l > profile.total:
        return None
    if k+l == profile.total:
        return profile.grids(k)
    P, R = W//b, W//a
    if l > R*(H//b) or k > P*(H//a):
        return None
    if R % P not in (0, 1, P-1) and not (k % profile.p or l % profile.r):
        parts = decompose(H, a, b, profile.g, l//profile.r, k//profile.p)
        return None if parts is None else _groups(a, b, parts, profile.p, profile.r)
    for t in _candidates(P, R, H, a, b, l):
        grids = _with_layers(W, H, a, b, k, l, t)
        if grids is not None:
            return grids
    return None


def prepare_decimal_cli(*, factors=2):
    """Allow command-local decimal products of input dimensions."""
    import sys
    if hasattr(sys, "get_int_max_str_digits"):
        limit = sys.get_int_max_str_digits()
        required = factors*max(map(len, sys.argv))+16
        if limit and required > limit:
            sys.set_int_max_str_digits(required)


if __name__ == "__main__":
    import argparse
    import json

    prepare_decimal_cli()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", nargs=4, type=int, metavar="dimension",
                        help="W H a b, in that order")
    parser.add_argument("--split", nargs=2, type=int, metavar=("k", "l"))
    args = parser.parse_args()
    case = tuple(args.board)
    try:
        face = optimum(*case)
        k, l = args.split or (face.at(0), face.total-face.at(0))
        boxes = prescribed(*case, k, l)
    except (ValueError, NotImplementedError) as exc:
        parser.error(str(exc))
    if boxes is not None and not verify(*case, k, l, boxes):
        raise ArithmeticError("invalid grid certificate")
    print(json.dumps(dict(optimum=face.total, first=face.at(0), step=face.p*face.r,
                          count=face.size, split=[k, l], sampled=sampled(*case, k, l),
                          fits=boxes is not None, grids=boxes)))
