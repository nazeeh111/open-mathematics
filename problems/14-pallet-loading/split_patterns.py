"""Optimal orientation counts for the rectangular family in Sampling a pallet packing.

The board dimensions keep their supplied order. A horizontal tile has
the longer side across. Every area floor refers to the gcd-normalized
board. Divide by gcd(u,v) and round both board dimensions down first.
Coordinates in the certificate are in units of gcd(u,v). Neither indexing
operation enumerates the allowed counts, the array, or individual tiles.
"""

from dataclasses import dataclass

from math import gcd

from cyclic import Array, Grid, normalized


@dataclass(frozen=True)
class Family:
    """a=t*s, b=a+1, p=a*b, W=M*p+t*a, H=N*p+s*a."""

    t: int
    s: int
    M: int
    N: int

    def __post_init__(self):
        if not (all(type(j) is int for j in (self.t, self.s, self.M, self.N))
                and min(self.t, self.s) >= 2 and min(self.M, self.N) >= 0):
            raise ValueError("expected t,s >= 2 and M,N >= 0")

    @property
    def inputs(self):
        """The five positive integers W,H,a,b,n, with n the area floor."""
        a = self.t*self.s
        b = a+1
        W = a*(self.M*b+self.t)
        H = a*(self.N*b+self.s)
        return W, H, a, b, W*H//(a*b)

    @property
    def size(self):
        """Number of horizontal counts attaining the area floor."""
        return 2*self.M*self.N

    @property
    def optimum(self):
        """Maximum number of tiles, also when the area floor fails."""
        area = self.inputs[-1]
        return area if self.size else area+1-min(self.t, self.s)

    def boundary(self):
        """When M*N == 0 map every optimal horizontal count to its grids.

        For M*N > 0 use count_at and layout at the area floor instead.
        At the boundary the optimum is strictly smaller and at most two
        counts are possible. Coordinates remain in normalized units.
        """
        if self.size:
            raise ValueError("requires M*N == 0")
        if self.M:
            other = Family(self.s, self.t, 0, self.M)
            return {
                self.optimum-k: tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)
                                      for g in grids)
                for k, grids in other.boundary().items()
            }
        t, s = self.t, self.s
        a = t*s
        b = a+1
        rows = self.N*a
        layouts = {}
        if s >= t:
            layouts[0] = (Grid(0, 0, a, b, t, rows+s-1),)
        if s <= t:
            bottom = (Grid(0, 0, a, b, t, rows),) if rows else ()
            layouts[s*(t-1)] = bottom+(Grid(0, rows*b, b, a, t-1, s),)
        return layouts

    def count_at(self, index):
        """The index-th feasible horizontal count in increasing order, from 0."""
        if type(index) is not int or not 0 <= index < self.size:
            raise IndexError("horizontal count index out of range")
        a = self.t*self.s
        h = index//2*a + index%2*(a-1)
        return a*(self.M*self.s+1) + (a+1)*h

    def rank(self, k):
        """Inverse of count_at. None proves this count impossible at n."""
        if type(k) is not int or not 0 <= k <= self.inputs[-1]:
            raise ValueError("expected a count from zero to the area floor")
        a = self.t*self.s
        h, r = divmod(k-a*(self.M*self.s+1), a+1)
        if r or not 0 <= h < a*self.M*self.N or h%a not in (0, a-1):
            return None
        return 2*(h//a) + int(h%a != 0)

    def layout(self, k):
        """Return a random-access packing, or None if no packing has this split."""
        i = self.rank(k)
        if i is None:
            return None
        return Layout(self, i)


@dataclass(frozen=True)
class Layout:
    """The optimal packing indexed by an admissible count's rank."""

    family: Family
    index: int

    def __post_init__(self):
        self.family.count_at(self.index)  # range check

    @property
    def size(self):
        """Number of grids in this packing."""
        z = self.family
        side = z.t if self.index%2 else z.s
        return (side+1)**2 + z.M*z.N + (z.M>1) + (z.N>1)

    def grid_at(self, i):
        """Grid at zero-based index i. The grids have disjoint interiors."""
        if type(i) is not int or not 0 <= i < self.size:
            raise IndexError("grid index out of range")
        z = self.family
        if self.index%2:
            free = z.M*z.N-1-self.index//2
            g = _grid(z.s, z.t, z.N, z.M, free, i)
            return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)
        return _grid(z.t, z.s, z.M, z.N, self.index//2, i)


def _grid(t, s, M, N, free, i):
    """The first 'free' of the MN-1 optional squares use horizontal tiles."""
    a = t*s
    b = a+1
    p = a*b
    if i < (s+1)**2:
        row, col = divmod(i, s+1)
        d = int(row+col > s)
        x, y = t*b*col-t*d, a*row+d
        if row+col == s:
            return Grid(x, y, a, b, t, 1)
        return Grid(x, y, b, a, t, 1)
    i -= (s+1)**2
    if i == 0:
        return Grid(0, b+s*a, a, b, b+t, a-1)
    if M > 1:
        if i == 1:
            return Grid(p+t*a, 0, b, a, (M-1)*a, s)
        i -= 1
    if N > 1:
        if i == 1:
            return Grid(0, p+s*a, a, b, t, (N-1)*a)
        i -= 1
    # Remaining i ranges from 1 to MN-1. Skip square zero in the base.
    row, col = divmod(i, M)
    x, y = t*a+p*col, s*a+p*row
    if i <= free:
        return Grid(x, y, b, a, a, b)
    return Grid(x, y, a, b, b, a)


def recognize(A, B, u, v, n):
    """Return Family for a matching request at the gcd-normalized area floor.

    For a recognized instance, size == 0 means the area floor is impossible.
    Unrecognized instances carry no conclusion.
    """
    W, H, x, y, _ = normalized(A, B, u, v, n)
    a, b = sorted((x, y))
    if b != a+1 or W%a or H%a:
        return None
    M, t = divmod(W//a, b)
    N, s = divmod(H//a, b)
    if min(t, s) < 2 or t*s != a or W*H//(a*b) != n:
        return None
    return Family(t, s, M, N)


@dataclass(frozen=True)
class Endpoints:
    """A family with two realizable horizontal counts at the area floor.

    The sample test can accept additional counts. Pass the original five
    integers to recognize_endpoints, or supply reduced parameters directly.
    """

    a: int
    d: int
    t: int
    s: int

    def __post_init__(self):
        a, d, t, s = self.a, self.d, self.t, self.s
        if not (all(type(x) is int for x in (a, d, t, s))
                and a > 0 and d > 0 and min(t, s) >= 2 and gcd(a, d) == 1
                and d*(s+t) < a+d and s*t % a == 0):
            raise ValueError("invalid parameters for the two endpoint family")

    @property
    def inputs(self):
        a, b = self.a, self.a+self.d
        W, H = a*(b+self.t), a*(b+self.s)
        return W, H, a, b, W*H//(a*b)

    @property
    def counts(self):
        """The only two geometric horizontal counts at the optimum."""
        W, H, a, b, n = self.inputs
        c = self.t*self.s//a
        return a*(self.s+c), n-a*(self.t+c)

    @property
    def passing_count(self):
        """Number of distinct horizontal counts passing the table test."""
        return self.t*self.s//self.a*(self.d**2-1)+2

    def passes(self, k):
        """A closed formula for the table test at the optimum."""
        W, H, a, b, n = self.inputs
        if type(k) is not int or not 0 <= k <= n:
            raise ValueError("expected a count between zero and the optimum")
        lo, hi = self.counts
        h, r = divmod(k-lo, b)
        return (lo <= k <= hi and r == 0
                and (-h*self.d**2) % a <= self.s*self.t//a*self.d**2)

    def layout(self, k):
        """Return a realizing layout, or None for any other count."""
        if not self.passes(k) or k not in self.counts:
            return None
        flip = k == self.counts[1]
        s, t = (self.t, self.s) if flip else (self.s, self.t)
        a, b = self.a, self.a+self.d
        g = gcd(t, a)
        R, T = t//g, a//g
        e = s//T
        array = Array(R, T, g*b, g*a, e*b, e*a)
        top = Grid(0, array.height, a, b, b+t, a-s*t//a)
        return EndpointLayout(array, top, flip)


@dataclass(frozen=True)
class EndpointLayout:
    """A cyclic array with one more grid. Transpose the whole if needed."""

    array: Array
    top: Grid
    transpose: bool

    @property
    def size(self):
        return (self.array.R + self.array.T)**2 + 1

    def grid_at(self, i):
        if type(i) is not int or not 0 <= i < self.size:
            raise IndexError("grid index out of range")
        g = self.top
        if i != self.size-1:
            row, col = divmod(i, self.array.R+self.array.T)
            g = self.array.grid_at(col, row, g.w, g.h)
        if self.transpose:
            return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)
        return g


def recognize_endpoints(A, B, u, v, n):
    """Return Endpoints for a match at the gcd-normalized area floor."""
    W, H, x, y, _ = normalized(A, B, u, v, n)
    a, b = sorted((x, y))
    if W%a or H%a or n != W*H//(a*b):
        return None
    try:
        return Endpoints(a, b-a, W//a-b, H//a-b)
    except ValueError:
        return None
