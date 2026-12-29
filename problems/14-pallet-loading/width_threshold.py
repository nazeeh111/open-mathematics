"""Exact width thresholds for a family of pallets and its capacity equivalents.

Pass the original dimensions to bounds, decide and verify. A Plan records a
model with b = d*a + 1. The actual normalized tile sides are short and long.
Grids use those actual sides in the original wall order. To recover physical
lengths, multiply the coordinates and tile sizes by the original tile gcd.
Only the model's area floor determines the possible one-tile gain.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized


def threshold(beta, s):
    """First q in the model progression attaining the model area bound."""
    if type(beta) is not int or type(s) is not int or beta < 2 or s < 1:
        raise ValueError("expected integers beta >= 2 and s >= 1")
    a = beta*s+1
    h = a-s
    return (h+1)*(a-1) + (a*(s-1) if beta%2 == 0 else 0)


def _point(x, a, short, d, rem):
    """Map a model origin to the actual axis without enumerating tile counts."""
    # With j long sides, the best image is short*((x-j)//a) + j*rem.
    # A floor plateau ends at j = x mod a, or at the last feasible j.
    # Along the congruence class the objective is affine.
    last = x//(d*a+1)
    first = x % a
    best = short*((x-last)//a) + last*rem
    if first > last:
        return best
    end = last - (last-first) % a
    return max(best, short*((x-first)//a) + first*rem,
               short*((x-end)//a) + end*rem)


def _turn(g):
    return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)


@dataclass(frozen=True)
class Plan:
    """Canonical witness with model width first. W, H, a and b are model sizes."""
    beta: int
    s: int
    d: int
    q: int
    transpose: bool
    short: int
    long: int

    @property
    def a(self):
        return self.beta*self.s+1

    @property
    def h(self):
        return self.a-self.s

    @property
    def b(self):
        return self.d*self.a+1

    @property
    def H(self):
        return self.beta*self.b+(self.d+self.h)*self.a

    @property
    def W(self):
        return self.q*self.b+1

    @property
    def _initial(self):
        return self.s if self.beta%2 == 0 else 0

    @property
    def _repeats(self):
        return max(0, self._initial-1)

    @property
    def _attains(self):
        return self.q >= threshold(self.beta, self.s)

    @property
    def count(self):
        """Optimum shared by the model and the actual pallet."""
        return self.q*(self.d+self.h)+self.beta*(self.W//self.a)+int(self._attains)

    @property
    def slots(self):
        """Five initial, twenty per return and three terminal grid slots."""
        return 8+20*(self.h-1) if self._attains else 2

    def _side(self, i):
        """Upper side flag, its band count, previous returns on this side."""
        e = self._initial
        if i <= e:
            return False, self.beta//2, i-1
        pairs, lower = divmod(i-e-1, 2)
        if lower:
            return False, self.beta//2, e+pairs
        return True, (self.beta-1)//2, pairs

    def _mark(self, i):
        return i*(self.a-1)+self.a*min(i-1, self._repeats)

    def _grids(self, i):
        """Model grids with left edges in stage i. Zero extents are omitted."""
        a, b, d, h, W, H = self.a, self.b, self.d, self.h, self.W, self.H
        if not self._attains:
            return (Grid(0, 0, a, b, W//a, self.beta),
                    Grid(0, self.beta*b, b, a, self.q, d+h))
        if i == h:
            # The last advance is from above. A joins the lower bands.
            x = self._mark(h)*b
            lower = self.beta//2+1
            return (Grid(x, 0, a, b, (W-x)//a, lower),
                    Grid(x+1, lower*b, b, a, (W-x-1)//b, d+h),
                    Grid(x, lower*b+(d+h)*a, a, b, (W-x)//a, self.beta-lower))

        # Levels in this stage are measured from the wall of the return.
        top, K, j = self._side(max(1, i))
        other = self.beta-1-K
        u = K*self.s-j
        U = u*a+K*b

        def box(y, left, right, tw, th, rows):
            cols, rem = divmod(right-left, tw)
            if rows < 0 or cols < 0 or rem:
                raise ArithmeticError("invalid run")
            return Grid(left, H-y-rows*th if top else y, tw, th, cols, rows)

        def D(y, rows, left, right):
            return box(y, left, right, b, a, rows)

        def B(y, bands, left, right):
            return box(y, left, right, a, b, bands)

        if i == 0:
            x = self._mark(1)*b
            w = other*self.s
            return (D(0, u, 0, x), B(u*a, K+1, 0, x+1),
                    D(U+b, d+1, 0, x), B(H-w*a-other*b, other, 0, x+1),
                    D(H-w*a, w, 0, x))

        # X and F are consecutive advances. Y denotes the intervening
        # return. On a repeat, T and G allow two more exchanges.
        X, F = self._mark(i)*b, self._mark(i+1)*b
        z, c = divmod(j, K)
        p = K-c
        Y = X+(i+z)*b
        Z = Y+b
        L = (u-1)*a+(p-1)*b
        w = h-i-u
        zz, cc = divmod(i-1-j, other) if other else (0, 0)
        pp = other-cc
        v = i-1 if i <= self._initial else 0
        r = i-v
        repeat = i <= self._repeats
        T = X+(a-1)*b+1 if repeat else F+1
        G = X+a*b if repeat else F

        def cut(start, phase):
            return start+(phase-start)%a

        return (
            # Unused rows, including the one consumed at Y.
            D(0, u-1, X, F), D((u-1)*a, 1, X, Y), D(H-w*a, w, X, F),
            # Vertical bands on the assigned side and on the opposite side.
            B(u*a, p, cut(X, z), Y), B(u*a+p*b, c, cut(X, z+1), Y+1),
            B((u-1)*a, p-1, Y, cut(F, z)),
            B(L+(d+1)*a, c+1, Y+1, Z), B(L, c+1, Z, cut(F, z+1)),
            B(H-w*a-pp*b, pp, cut(X, zz), cut(F, zz)),
            B(H-w*a-other*b, cc, cut(X, zz+1), cut(F, zz+1)),
            # A, the rows in phase 1 and the rows in phase 0.
            B(U+(d+r)*a, 1, X, T),
            D(U, d, X+1, Y+1), D(U+d*a, r, X+1, T),
            D(U+(d+r)*a+b, v, X+1, T),
            D(L, d+1, Y, Z), D(U-a, d+1, Z, G),
            # Two additional cuts before a return on the same side.
            B(U+d*a, 1, T, G) if repeat else None,
            B(U-a, 1, G, F+1) if repeat else None,
            D(U+d*a+b, i, T, F+1) if repeat else None,
            D(U-a+b, d+1, G, F) if repeat else None,
        )

    def _export(self, g):
        """Move each whole grid by the common superadditive coordinate map."""
        if self.short != self.a or self.long != self.b:
            args = self.a, self.short, self.d, self.long % self.short
            w, h = ((self.short, self.long) if g.w == self.a
                    else (self.long, self.short))
            g = Grid(_point(g.x, *args), _point(g.y, *args), w, h, g.columns, g.rows)
        return _turn(g) if self.transpose else g

    def grid_at(self, index):
        """Return the normalized grid at a zero-based slot, or None if empty."""
        if type(index) is not int or not 0 <= index < self.slots:
            raise IndexError(index)
        if index < 5:
            i, local = 0, index
        else:
            stage, local = divmod(index-5, 20)
            i = stage+1
        g = self._grids(i)[local]
        if g is None or not g.rows or not g.columns:
            return None
        return self._export(g)

    def _stage(self, index):
        """Stage and local tile index by inverting the prefix count."""
        if not self._attains:
            return 0, index
        stride = ((self.a-1)*self.H+self.beta)//self.a
        if index < stride:
            return 0, index
        repeats = self._repeats
        last = self.h*stride+repeats*self.H-(self.beta-1)
        if index >= last:
            return self.h, index-last
        index -= stride
        long = stride+self.H
        if index < repeats*long:
            stage, offset = divmod(index, long)
            return 1+stage, offset
        stage, offset = divmod(index-repeats*long, stride)
        return 1+repeats+stage, offset

    def tile_at(self, index):
        """Tile order is slot order, then row-major on the returned axes."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        i, local = self._stage(index)
        for g in self._grids(i):
            if g is None:
                continue
            total = g.rows*g.columns
            if local < total:
                g = self._export(g)
                row, col = divmod(local, g.columns)
                return Grid(g.x+col*g.w, g.y+row*g.h, g.w, g.h, 1, 1)
            local -= total
        raise ArithmeticError("missing tile in stage")


def _profile(W, H, short, long, flip):
    """Recover a model with the same two lists of line capacities."""
    d, rem = divmod(long, short)
    q, rest = divmod(W, long)
    C, T = divmod(H, short)
    if not rem or rest >= short:
        return None
    # First i for which removing i long sides frees d*i + 1 short sides.
    first = (short-rest+rem-1)//rem
    if first <= q:
        a = first+1
        s = q%a+1
        beta, error = divmod(a-1, s)
    else:
        # No width crossing is visible. The height fixes beta instead.
        s = q+1
        beta, error = divmod(C-d-1+s, d+s)
        a = beta*s+1
    if error or beta < 2 or d < a-s:
        return None
    if C != d*(beta+1)+a-s or not beta*rem <= T < (beta+1)*rem:
        return None
    # Floor((rest+i*rem)/short) rises exactly at i=k*a-1.
    K = (q+1)//a
    if K:
        for k in (1, K):
            if not rest+(k*a-2)*rem < k*short <= rest+(k*a-1)*rem:
                return None
    if rest+q*rem >= (K+1)*short:
        return None
    return Plan(beta, s, d, q, flip, short, long)


def bounds(A, B, u, v):
    """Return (optimum, plan), or (None, None) outside the family.

    A matched model of width one has optimum zero, not an unknown answer.
    """
    W, H, a, b, _ = normalized(A, B, u, v, 1)
    short, long = sorted((a, b))
    for width, height, flip in ((W, H, False), (H, W, True)):
        plan = _profile(width, height, short, long, flip)
        if plan is not None:
            return plan.count, plan
    return None, None


def decide(A, B, u, v, n):
    """Return True or False in the family and None outside."""
    normalized(A, B, u, v, n)
    optimum, _ = bounds(A, B, u, v)
    return None if optimum is None else n <= optimum


def verify(A, B, u, v, n, plan):
    """Check the arithmetic certificate without requesting any grid."""
    normalized(A, B, u, v, n)
    if type(plan) is not Plan:
        return False
    fields = vars(plan)
    return (fields.keys() == Plan.__annotations__.keys()
            and all(type(fields[name]) is t for name, t in Plan.__annotations__.items())
            and plan == bounds(A, B, u, v)[1] and n <= plan.count)
