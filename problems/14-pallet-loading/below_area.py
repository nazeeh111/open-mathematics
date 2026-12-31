"""Physical certificates for One tile below the area bound in pallet loading.

All public board arguments are width, height, tile side 1, tile side 2.
The independent reader accepts up to nine grids in either orientation.
"""
from itertools import combinations
from math import gcd


def _positive(*values):
    return all(type(z) is int and z > 0 for z in values)


class Reader:
    """Read original, unscaled grid coordinates without using the construction."""

    def __init__(self, W, H, a, b, grids):
        if (not _positive(W, H, a, b) or type(grids) is not tuple
                or not 1 <= len(grids) <= 9):
            raise ValueError("invalid inputs or number of grids")
        boxes = []
        count = 0
        for grid in grids:
            if (type(grid) is not tuple or len(grid) != 6
                    or any(type(k) is not int for k in grid)):
                raise ValueError("bad grid record")
            x, y, u, v, c, r = grid
            if ((u, v) not in ((a, b), (b, a)) or not 0 <= x <= W
                    or not 0 <= y <= H or not 1 <= c <= W or not 1 <= r <= H):
                raise ValueError("bad orientation, origin or counts")
            X, Y = x+c*u, y+r*v
            if X > W or Y > H:
                raise ValueError("grid outside board")
            boxes.append((x, y, X, Y))
            count += c*r
        for (x, y, X, Y), (s, t, S, T) in combinations(boxes, 2):
            if max(x, s) < min(X, S) and max(y, t) < min(Y, T):
                raise ValueError("overlapping grids")
        self.grids = grids
        self.count = count
        self.waste = W*H-a*b*count

    def tile(self, index):
        """Return (x, y, width, height) at one zero-based index."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("tile outside the packing")
        for x, y, u, v, c, r in self.grids:
            if index < c*r:
                row, col = divmod(index, c)
                return x+u*col, y+v*row, u, v
            index -= c*r
        raise ArithmeticError("unreachable")


def verify(W, H, a, b, request, grids):
    """Decide acceptance of this physical certificate."""
    if not _positive(request):
        return False
    try:
        return Reader(W, H, a, b, grids).count >= request
    except ValueError:
        return False


def _residues(a, b, t):
    P = a*b
    F = b*((-pow(b, -1, a)) % a)
    D = a*((-t*pow(a, -1, b)) % b)
    return F, P-1-F, D, P-t-D


def dimensions(a, b, t, p, q, sign_a=-1, sign_b=-1):
    """Return W,H,a,b for normalized parameters, in the paper's sign convention."""
    if (not _positive(a, b, t) or gcd(a, b) != 1 or t >= min(a, b)
            or not all(type(z) is int and z >= 0 for z in (p, q))
            or not all(type(z) is int and abs(z) == 1 for z in (sign_a, sign_b))):
        raise ValueError("invalid family parameters")
    P = a*b
    F, G, D, E = _residues(a, b, t)
    return ((F if sign_a < 0 else P-F) + (D if sign_b < 0 else P-D) + p*P,
            (G if sign_b < 0 else P-G) + (E if sign_a < 0 else P-E) + q*P,
            a, b)


def _plan(W, H, a, b, t, p, q, sign_a, sign_b):
    P = a*b
    F, G, D, E = _residues(a, b, t)
    S, T = F+1, G+1
    grids = []

    def add(x, y, width, height, u, v):
        c, cw = divmod(width, u)
        r, rh = divmod(height, v)
        if cw or rh or min(c, r) < 0:
            raise ArithmeticError("grid dimension")
        if c and r:
            grids.append((x, y, u, v, c, r))

    def positive(x, y, w, h):
        C, V = w-(P-D), h-(P-E)
        add(x, y, C, V, b, a)
        add(x+C, y, P-D, V-1, a, b)
        add(x, y+V, C-1, P-E, a, b)
        add(x+C, y+V, P-D, P-E, a, b)

    def mixed(x, y):
        R = P-D
        add(x, y, F, P, b, a)
        add(x, y+P+1, R, S+E-P-1, a, b)
        add(x+F, y, R, E, a, b)
        add(x+R, y+E, F, S, b, a)
        add(x+F, y+E, R-F-1, P-E, a, b)

    def chain(widths, heights, gaps):
        x = y = 0
        f, g = widths[0], heights[0]
        add(0, 0, f, g, b, a)
        for (s, z), nf, ng in zip(gaps, widths[1:], heights[1:], strict=True):
            X, Y = x+f+s, y+g-z
            add(x, y+g, X-x, H-y-g, a, b)
            add(x+f, 0, X+nf-x-f, Y, a, b)
            add(X, Y, nf, ng, b, a)
            x, y, f, g = X, Y, nf, ng
        if x+f != W or y+g != H:
            raise ArithmeticError("chain does not end at corner")

    if sign_a == sign_b == 1:
        positive(0, 0, W, H)
    elif sign_a == -1 and sign_b == 1:
        if p and q:
            w, h = T+P-D, S+P-E
            chain((F, F+(p-1)*P), (S+q*P, S+P), ((w, h),))
            positive(F, E+(q-1)*P, w, h)
        elif D < min(F, T):
            mixed(0, 0)
            w, h = F+P-D, S+E
            add(w, 0, p*P, S, b, a)
            add(w, S, p*P, E, a, b)
            add(0, h, F, q*P, b, a)
            add(F, h, W-F, q*P, a, b)
        else:
            return None
    elif sign_a == sign_b == -1 and p and D < F:
        if D < T:
            if not q:
                return None
            w, h = F+P-D, S+E
            chain((F+P, F+p*P), (G, G+(q-1)*P), ((-w, -h),))
            mixed(D, G)
        elif 2*S > P+D:
            if not q:
                return None
            J = 2*S-1-P-D
            I = P+t-J
            chain((F, F, F+(p-1)*P), (G, G+P, G+q*P),
                  ((-J, -1), (1, I)))
        else:
            Z = 3*S-P-D
            chain((F, F, F, F+(p-1)*P), (G, G, G, G+q*P),
                  ((1, G), (1, G-E+T), (1-Z, -1)))
    else:
        return None
    return tuple(grids)


def certificate(width, height, side1, side2):
    """Return up to nine original-unit grids on recognized inputs, else None.

    Failure to produce a certificate has no negative implication for packing.
    """
    if not _positive(width, height, side1, side2):
        raise ValueError("positive integers required")
    scale = gcd(side1, side2)
    for transpose in (False, True):
        W, H = (height//scale, width//scale) if transpose else (width//scale, height//scale)
        for a, b in ((side1//scale, side2//scale), (side2//scale, side1//scale)):
            P = a*b
            t = W*H % P
            if not 1 <= t < min(a, b):
                continue
            sa, sb = 1 if W % a == 1 else -1, 1 if H % b == 1 else -1
            if sa == 1 and sb == -1:
                continue
            w0, h0, _, _ = dimensions(a, b, t, 0, 0, sa, sb)
            p, r = divmod(W-w0, P)
            q, s = divmod(H-h0, P)
            if r or s or min(p, q) < 0:
                continue
            plan = _plan(W, H, a, b, t, p, q, sa, sb)
            if plan is None:
                continue
            scaled = []
            for x, y, u, v, c, d in plan:
                if transpose:
                    x, y, u, v, c, d = y, x, v, u, d, c
                scaled.append((scale*x, scale*y, scale*u, scale*v, c, d))
            return tuple(scaled)
    return None


class Consecutive:
    """Indexed optima in the short-wall family and one-below period extensions."""

    def __init__(self, a, t, q):
        if (not _positive(a, t) or type(q) is not int or q < 0
                or t >= a or a < 3):
            raise ValueError("invalid consecutive family parameters")
        b = a+1
        w, height, _, _ = dimensions(a, b, t, 0, q)
        k = q
        if t*(q+1) > a-2:
            if (a-2) % t:
                raise ValueError("unsupported endpoint of the progression")
            k = (a-2)//t-1
        h = (k+1)*b-t
        self.width, self.height = w, height
        self.a, self.b, self.t = a, b, t
        self.columns, self.rows = a+t-1, h
        self.base_height = a*h + a-t
        self.exact = (k == q)
        self.periods = q-k
        self.count = self.columns*h+w*self.periods

    def tile(self, index):
        """Return the indexed tile at the original scale of this family."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("tile outside the packing")
        a, b = self.a, self.b
        w, h = self.columns, self.rows
        if index >= w*h:
            block, k = divmod(index-w*h, self.width)
            y = self.base_height+block*a*b
            if k < (a-1)*b:
                row, col = divmod(k, a-1)
                return col*b, y+row*a, b, a
            row, col = divmod(k-(a-1)*b, self.t)
            return (a-1)*b+col*a, y+row*b, a, b
        j, i = divmod(index, w)

        def f(z):
            return z*(a-1)//w

        bit = f(i+j+1)-f(i+j)
        return (i*a+f(i+j)-f(j), j*b-f(i+j)+f(i), a+bit, b-bit)
