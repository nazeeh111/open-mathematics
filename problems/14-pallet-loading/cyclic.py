"""Two exact promises for binary pallet loading, and verifiers for general boards.

All five input numbers refer to the original board.  Coordinates of certificates
refer to the integer board after division by gcd(a,b).  No verifier expands a
grid or a cyclic array.  Only the test helpers materialize small layouts.
"""
from dataclasses import dataclass
from math import gcd


def _positive(*values):
    return all(type(v) is int and v > 0 for v in values)


def normalized(A, B, a, b, n):
    if not _positive(A, B, a, b, n):
        raise ValueError("expected five positive integers")
    g = gcd(a, b)
    return A // g, B // g, a // g, b // g, n


@dataclass(frozen=True)
class Grid:
    x: int
    y: int
    w: int
    h: int
    columns: int
    rows: int


def verify_grids(A, B, a, b, n, grids):
    """Check a flat grid certificate against the original five integers."""
    W, H, a, b, _ = normalized(A, B, a, b, n)
    count = 0
    boxes = []
    for grid in grids:
        if type(grid) is not Grid:
            return False
        x, y, w, h = grid.x, grid.y, grid.w, grid.h
        if not (_positive(w, h, grid.columns, grid.rows)
                and (w, h) in ((a, b), (b, a))
                and type(x) is int and type(y) is int):
            return False
        right, top = x + w * grid.columns, y + h * grid.rows
        if not (0 <= x < right <= W and 0 <= y < top <= H):
            return False
        for l, d, r, u in boxes:
            if max(l, x) < min(r, right) and max(d, y) < min(u, top):
                return False
        boxes.append((x, y, right, top))
        count += grid.columns * grid.rows
    return count >= n


@dataclass(frozen=True)
class Array:
    """R zeros and T ones per period.  Ones use N by C, zeros D by M."""
    R: int
    T: int
    N: int
    D: int
    M: int
    C: int

    @property
    def width(self):
        return self.T * self.N + self.R * self.D

    @property
    def height(self):
        return self.R * self.M + self.T * self.C

    @property
    def waste(self):
        return self.R * self.T * (self.N - self.D) * (self.M - self.C)

    @property
    def area_covered(self):
        return (self.R + self.T) * (self.T * self.N * self.C + self.R * self.D * self.M)

    def grid_at(self, i, j, a, b):
        """Random access to one of the (R+T)^2 grids, using normalized sides."""
        length = self.R + self.T
        if not (0 <= i < length and 0 <= j < length):
            raise IndexError("block index outside the array")
        if not _aligned(self, a, b):
            a, b = b, a
        if not _aligned(self, a, b):
            raise ValueError("incompatible grid sizes")

        def ones(q):
            periods, extra = divmod(q, length)
            return periods * self.T + min(extra, self.T)

        z = i + j
        x = i * self.D + (self.N - self.D) * (ones(z) - ones(j))
        y = j * self.C + (self.M - self.C) * (j - ones(z) + ones(i))
        if z % length < self.T:
            return Grid(x, y, a, b, self.N // a, self.C // b)
        return Grid(x, y, b, a, self.D // b, self.M // a)


def _aligned(z, a, b):
    return z.N % a == z.M % a == z.D % b == z.C % b == 0


def verify_array(A, B, a, b, n, z):
    """Check the constant-parameter array.  Unused space beyond it is allowed."""
    W, H, a, b, _ = normalized(A, B, a, b, n)
    return (type(z) is Array and _positive(z.R, z.T, z.N, z.D, z.M, z.C)
            and z.N >= z.D and z.M >= z.C
            and (_aligned(z, a, b) or _aligned(z, b, a))
            and z.width <= W and z.height <= H and z.area_covered >= n * a * b)


def bar_bound(W, H, m):
    x, y = W % m, H % m
    return min(x * y, (m - x) * (m - y))


def representations(length, a, b):
    """Number of nonnegative solutions to ai + bj = length, coprime a,b."""
    first = a * (length * pow(a, -1, b) % b)
    return max(0, 1 + (length - first) // (a * b))


def _candidates(W, H, a, b, k):
    """Use a negative residues and b positive residues, then try the reverse."""
    for a, b in ((a, b), (b, a)):
        r, s = -W % a, -H % a
        u, v = W % b, H % b
        if r * s != k or u * v != k:
            continue
        d = gcd(r, u)
        R, T = r // d, u // d
        e = v // R
        N = a * (d * pow(a, -1, b) % b)
        M = a * (e * pow(a, -1, b) % b)
        yield Array(R, T, N, N - d, M, M - e)


def decide(A, B, a, b, n):
    """Return a witness or None (NO) on the stated promises. Reject off-promise.

    Both lengths have at most one representation. Require positive waste
    smaller than both sides or simultaneously tight at both bar bounds.
    """
    W, H, a, b, _ = normalized(A, B, a, b, n)
    k = W * H - n * a * b
    if k < 0:
        return None
    if (not k or (k >= min(a, b) and
                  not (k == bar_bound(W, H, a) == bar_bound(W, H, b)))
            or max(representations(W, a, b), representations(H, a, b)) > 1):
        raise ValueError("outside the cyclic-array decision theorem")
    for z in _candidates(W, H, a, b, k):
        if z.width == W and z.height == H and z.waste == k:
            return z
    return None


def footprint(W, H, a, b):
    """The smallest general bar-waste candidate after the area congruence."""
    product = a * b
    lower = max(bar_bound(W, H, a), bar_bound(W, H, b))
    return lower + (W * H - lower) % product


def _fold(x, a, b):
    return (x * pow(a, -1, b) % b, x * pow(b, -1, a) % a)


def fold_map(a, b, distinguished):
    """The sparse-coordinate map. It need not be monotone on the whole axis."""
    from bisect import bisect_right
    if not _positive(a, b) or gcd(a, b) != 1:
        raise ValueError("expected coprime positive tile sides")
    keep = [_fold(x, a, b) for x in (0, *distinguished)]
    left = sorted({i for i, _ in keep})
    right = sorted({j for _, j in keep})

    def f(x):
        i, j = _fold(x, a, b)
        return (x - a * (i - left[bisect_right(left, i) - 1])
                - b * (j - right[bisect_right(right, j) - 1]))

    return f
