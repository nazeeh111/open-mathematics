"""Column ranks at equality in the long-side bar bound.

solve(*instance) returns None outside the proved tests, False on an
exclusion and an indexed Plan on a certified yes. instance is the original
(A,B,a,b,n), each a positive integer. The proof uses scaled-down coordinates
for all internal calculations. grid_at and tile_at return original units.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd

from thin import floor_sum
from three import floor_hull
from waste_kernel import Grid, normalize


def _ceil(x, y):
    return (x + y - 1) // y


def _below(n, m, a, b, limit):
    """Count i in [0,n) with (a*i+b) mod m below limit."""
    if not 0 <= limit <= m:
        raise ArithmeticError("residue limit")
    return floor_sum(n, m, a, b) - floor_sum(n, m, a, b - limit)


@dataclass(frozen=True)
class Board:
    W: int
    H: int
    a: int
    b: int
    n: int
    s: int
    Q: int
    q: int
    c: int
    m: int
    beta: int
    D: int
    F: int
    ell: int
    g: int
    unit: int
    mu: int

    @property
    def band(self):
        return self.b + self.s * self.ell


def parameters(W, H, a, b, n):
    """Recognize the normalized family. Either side may be tried as height."""
    if not (2 <= a < b <= min(W, H) and gcd(a, b) == 1 and n > 0):
        return None
    inv = pow(b, -1, a)
    q, beta = W * inv % a, H * inv % a
    if not (0 <= W - q * b < a * b and 0 < H - beta * b < a * b and beta):
        return None
    for s in (1, -1):
        D, F = s * W % b, s * H % b
        if not (0 < D and (s > 0 or D < a) and 0 < F < a and D + F < b):
            continue
        if W * H - n * a * b != D * F:
            continue
        Q, S = (W - s * D) // b, (H - s * F) // b
        c, m = Q - q, S - beta
        ell = -s * b % a
        if m < 1 or m * ell != F:
            continue
        g, rem = divmod(c * ell - D, a)
        if rem:
            raise ArithmeticError("column congruence")
        unit = _ceil(a, ell)
        return Board(
            W, H, a, b, n, s, Q, q, c, m, beta, D, F, ell, g, unit, unit * ell - a
        )
    return None


def _split(board):
    """Solve q in m T for two vertical positions. Emit increasing runs."""
    m, c, q, a, ell, g, D = (
        board.m,
        board.c,
        board.q,
        board.a,
        board.ell,
        board.g,
        board.D,
    )
    if m % 2 == 0:
        return ((0, m // 2), (c, m // 2))
    if g % 2 == 0:
        return ((c // 2, m),)
    if m * D < a:
        return None
    target = (m * g + 1) // 2
    previous = 0
    for endpoint, _ in floor_hull(-a, 0, ell, g):
        if endpoint * m == target:
            parts = ((endpoint, m),)
            break
        if endpoint * m > target:
            copies, rem = divmod(target - previous * m, endpoint - previous)
            extra = int(rem != 0)
            parts = (
                (previous, m - copies - extra),
                (previous + rem, extra),
                (endpoint, copies),
            )
            break
        previous = endpoint
    else:
        raise ArithmeticError("missing lower hull segment")
    remaining = q - sum(count * _ceil(t * a, ell) for t, count in parts)
    if remaining < 0:
        return None
    run = {}
    for t, count in parts:
        lo, hi = _ceil(t * a, ell), (t * a + D) // ell
        if lo > hi:
            raise ArithmeticError("empty rank interval")
        filled = min(remaining, count * (hi - lo))
        remaining -= filled
        full, extra = divmod(filled, hi - lo) if lo < hi else (0, 0)
        run[hi] = run.get(hi, 0) + full
        run[lo] = run.get(lo, 0) + count - full - int(extra != 0)
        if extra:
            run[lo + extra] = run.get(lo + extra, 0) + 1
    if remaining:
        raise ArithmeticError("insufficient room")
    return tuple(sorted((x, n) for x, n in run.items() if n))


def _runs(runs, length, fn):
    value = 0
    for x, n in runs:
        take = min(n, length)
        value += fn(x) * take
        length -= take
    if length:
        raise ArithmeticError("invalid prefix length")
    return value


@dataclass(frozen=True)
class Plan:
    board: Board
    scale: int = 1
    transposed: bool = False
    runs: tuple[tuple[int, int], ...] = ()
    shortened: int = 0
    decrease: int = 0

    @property
    def removed(self):
        return _ceil(self.shortened, self.board.m)

    @property
    def count(self):
        return self.board.n - self.removed

    @property
    def waves(self):
        z = self.board
        p = z.q // z.unit
        L, f = divmod(self.shortened, z.m)
        return L, f, z.beta - L * z.m, z.g - L * (p + 1), p

    def _offset(self):
        _, f, k, _, _ = self.waves
        return self.board.m - f if k > self.board.m and f else 0

    def _short_column(self, row):
        z = self.board
        if self.runs:
            return (z.m + 1) // 2
        L, _, _, _, _ = self.waves
        return 1 + (row - 1) % z.m + (self._offset() if row > L * z.m else 0)

    def _wave(self, h):
        z = self.board
        row = h * z.m + 1
        return row, self._short_column(row)

    def _row_packets(self, i, j):
        z = self.board
        L, f, k, g, p = self.waves
        if not self.shortened:
            n = (z.m * z.g + z.beta - i) // z.beta
            return _below(n, z.m, z.beta, i - 1, j)
        i -= L * z.m
        if i <= 0:
            return (p + 1) * int((i - 1) % z.m < j)
        if k <= z.m:
            diagonal = g * int(i <= j)
            if j <= k:
                return diagonal
            n = (g * (z.m - k) + k - i) // k
            return diagonal + _below(n, z.m - k, k, i - 1, j - k)
        if i <= z.m:
            return p * int(i <= j) + int(i <= f and z.m - f + i <= j)
        return _below(p, z.m, k - z.m, i - z.m - 1, j)

    def _col_packets(self, i, j):
        z = self.board
        L, f, k, g, p = self.waves
        if not self.shortened:
            return _below(z.g, z.beta, z.m, j - 1, i)
        if i <= L * z.m:
            return (p + 1) * ((i + z.m - j) // z.m)
        i -= L * z.m
        base = L * (p + 1)
        if k <= z.m:
            if j <= k:
                return base + g * int(j <= i)
            return base + _below(g, k, z.m - k, j - k - 1, i)
        top = p * int(j <= i) + int(j > z.m - f and j - (z.m - f) <= i)
        if i <= z.m:
            return base + top
        n = (p * (k - z.m) + z.m - j) // z.m
        return base + top + _below(n, k - z.m, z.m, j - 1, i - z.m)

    def _all_packets(self, i):
        z = self.board
        q, r = divmod(z.m * z.g, z.beta)
        return i * q + min(i, r)

    def _residual(self, i):
        z = self.board
        return (
            i * z.q
            - z.unit * self._all_packets(i)
            + self.decrease * min(i, self.shortened)
        )

    def _first_slack(self, j):
        z = self.board
        full, rem = divmod(self.shortened, z.m)
        return (z.c - z.unit * z.g) * j + self.decrease * (
            full * j + min(max(0, j - self._offset()), rem)
        )

    def _row(self, i, j):
        """Rank and vacancy sums in row i through column j."""
        z = self.board
        if z.g < 0:
            x = max(0, min(z.q, i * z.q - (z.m - j) * z.c))
            return x, z.ell * x - (z.a * z.g * j if i == 1 else 0)
        if self.runs:
            x = _runs(self.runs, j, lambda t: t)
            gap = _runs(self.runs, j, lambda t: t * z.ell % z.a)
            if self.shortened and 2 * j > z.m:
                gap -= z.a
            return (x, gap) if i == 1 else (j * z.c - x, j * z.D - gap)
        n = self._row_packets(i, j)
        left = self._first_slack(z.m) - self._first_slack(j)
        shrink = self.decrease * int(i <= self.shortened and self._short_column(i) <= j)
        slack = max(0, self._residual(i) - max(left, self._residual(i - 1)))
        return z.unit * n + slack - shrink, z.mu * n + z.ell * (slack - shrink)

    def _col(self, i, j):
        """Rank and vacancy sums in column j through row i."""
        z = self.board
        if i == 0:
            return 0, 0
        if i == z.beta:
            return z.c, z.D
        if z.g < 0:
            x = max(0, min(z.c, i * z.q - (z.m - j) * z.c))
            return x, z.ell * x - z.a * z.g
        if self.runs:
            a, g = self._row(1, j)
            b, h = self._row(1, j - 1)
            return a - b, g - h
        n = self._col_packets(i, j)
        L, f, _, _, _ = self.waves
        short = (min(i, L * z.m) + z.m - j) // z.m
        short += int(0 < j - self._offset() <= min(f, i - L * z.m))
        shrink = self.decrease * short
        length = self._first_slack(j) - self._first_slack(j - 1)
        slack = max(
            0,
            min(
                length,
                self._residual(i) + self._first_slack(j) - self._first_slack(z.m),
            ),
        )
        return z.unit * n + slack - shrink, z.mu * n + z.ell * (slack - shrink)

    def crossing(self, i, j):
        """Horizontal rank P and endpoints X,Y of one crossing."""
        z = self.board
        if i == 0 or j == 0:
            return 0, 0, 0
        if i == z.beta + 1 or j == z.m + 1:
            return z.Q, z.W, z.W
        if not (0 < i <= z.beta and 0 < j <= z.m):
            raise IndexError((i, j))
        a, g = self._col(i, j)
        _, h = self._col(i - 1, j)
        b, _ = self._row(i, j - 1)
        P = a + b
        return P, P * z.b + z.s * h, P * z.b + z.s * g

    @property
    def slots(self):
        z = self.board
        return z.m * (z.beta + 1) + z.beta * (z.m + 1) + self.removed

    def _lift(self, grid):
        x, y, w, h, c, r = grid
        if self.transposed:
            x, y, w, h, c, r = y, x, h, w, r, c
        g = self.scale
        return Grid(g * x, g * y, g * w, g * h, c, r)

    def _strip(self, i, j, horizontal):
        z = self.board
        if horizontal:
            x = self.crossing(i, j)[2]
            end = self.crossing(i + 1, j)[1]
            y = (z.m - j) * z.band + i * z.b
            grid = Grid(x, y, z.b, z.a, (end - x) // z.b, z.band // z.a)
        else:
            x = self.crossing(i, j - 1)[1]
            end = self.crossing(i, j)[2]
            y = (i - 1) * z.b + (z.m + 1 - j) * z.band
            grid = Grid(x, y, z.a, z.b, (end - x) // z.a, 1)
        if not (0 <= x <= end <= z.W and end - x == grid.w * grid.cols):
            raise ArithmeticError("bad crossing interval")
        return grid

    def grid_at(self, index):
        """Count horizontal slots first. An empty slot gives None."""
        if type(index) is not int or not 0 <= index < self.slots:
            raise IndexError(index)
        z = self.board
        count = z.m * (z.beta + 1)
        if index >= self.slots - self.removed:
            # The short rightmost column of a grid with one deleted corner.
            if z.s < 0 or z.band == z.a:
                return None
            h = index - self.slots + self.removed
            r, j = self._wave(h)
            grid = self._strip(r - 1, j, True)
            return self._lift(
                Grid(
                    grid.x + (grid.cols - 1) * grid.w,
                    grid.y,
                    grid.w,
                    grid.h,
                    1,
                    grid.rows - 1,
                )
            )
        if index < count:
            j, i = divmod(index, z.beta + 1)
            grid = self._strip(i, j + 1, True)
            if (
                z.s > 0
                and i < self.shortened
                and i % z.m == 0
                and j + 1 == self._short_column(i + 1)
            ):
                grid = grid._replace(cols=grid.cols - 1)
        else:
            i, j = divmod(index - count, z.m + 1)
            grid = self._strip(i + 1, j + 1, False)
            if (
                z.s < 0
                and i < self.shortened
                and i % z.m == 0
                and j + 1 == self._short_column(i + 1)
            ):
                grid = grid._replace(cols=grid.cols - 1)
        return self._lift(grid) if grid.cols else None

    def _vertical(self, i):
        z = self.board
        if z.g < 0:
            gap = z.ell * i * z.q - (z.a * z.g * z.m if i else 0)
        elif self.runs:
            gap = sum(self._row(h, z.m)[1] for h in range(1, i + 1))
        else:
            gap = z.ell * i * z.q - z.a * self._all_packets(i)
        return (i * z.W + z.s * gap) // z.a

    def _vertical_row(self, i, j):
        z = self.board
        if j == 0:
            return 0
        return (self.crossing(i, j)[2] + z.s * self._row(i, j - 1)[1]) // z.a

    def _omitted(self, h):
        z = self.board
        i, j = self._wave(h)
        if z.s > 0:
            return (j * (z.band // z.a) - 1) * z.Q + self.crossing(i, j)[0] - 1
        horizontal = z.m * z.Q * (z.band // z.a)
        return horizontal + self._vertical(i - 1) + self._vertical_row(i, j) - 1

    def tile_at(self, index):
        """Zero-based tile index, returned as a one-tile grid."""
        z = self.board
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)

        def first_above(last, prefix, value):
            low, high = 0, last
            while high - low > 1:
                mid = (low + high) // 2
                if prefix(mid) > value:
                    high = mid
                else:
                    low = mid
            return high

        if self.removed:
            index += (
                first_above(self.removed, lambda h: self._omitted(h) - h, index)
                if self._omitted(0) <= index
                else 0
            )
        horizontal = z.m * z.Q * (z.band // z.a)
        if index < horizontal:
            layer, rank = divmod(index, z.Q)
            block, row = divmod(layer, z.band // z.a)
            j = block + 1
            i = first_above(z.beta + 1, lambda r: self.crossing(r, j)[0], rank) - 1
            g = self._strip(i, j, True)
            col = rank - self.crossing(i, j)[0]
        else:
            rank = index - horizontal
            i = first_above(z.beta, self._vertical, rank)
            rank -= self._vertical(i - 1)
            j = first_above(z.m + 1, lambda t: self._vertical_row(i, t), rank)
            g = self._strip(i, j, False)
            row, col = 0, rank - self._vertical_row(i, j - 1)
        if not (0 <= col < g.cols and 0 <= row < g.rows):
            raise ArithmeticError("tile index did not fall in its grid")
        return self._lift(Grid(g.x + g.w * col, g.y + g.h * row, g.w, g.h, 1, 1))


def analyze(z, scale=1, transposed=False):
    """Solve a Board from parameters, using only the proved branches."""
    if z.beta * z.q != z.m * z.c or min(z.c, z.q) <= 0:
        return False
    if z.g < 0:
        return Plan(z, scale, transposed)
    if (z.c * z.ell // z.a) * z.mu < z.ell:
        if z.beta * (z.q // z.unit) < z.m * z.g:
            return False
        return Plan(z, scale, transposed)
    if z.beta == 2 and z.D < z.a:
        runs = _split(z)
        if runs is None:
            return False
        return Plan(z, scale, transposed, runs)
    return None


def solve(A, B, a, b, n):
    """False means impossible. A Plan may contain more than n tiles."""
    z = normalize(A, B, a, b, n)
    K = min((z.W % z.b) * (z.H % z.b), (-z.W % z.b) * (-z.H % z.b))
    if z.waste < K:
        return False
    for transposed in (False, True):
        W, H = (z.H, z.W) if transposed else (z.W, z.H)
        d = parameters(W, H, z.a, z.b, (W * H - K) // (z.a * z.b))
        if d:
            answer = analyze(d, gcd(a, b), transposed)
            if answer or (answer is False and n == d.n):
                return answer
            if n < d.n:
                plan = lower_plan(d, gcd(a, b), transposed)
                if plan and n <= plan.count:
                    return plan
    return None


def decide(A, B, a, b, n):
    result = solve(A, B, a, b, n)
    return None if result is None else bool(result)


def lower_plan(z, scale=1, transposed=False):
    """A lower packing for the two-position or single-slope test."""
    if (
        z.beta == 2
        and z.D < z.a
        and z.beta * z.q == z.m * z.c
        and min(z.c, z.q) > 0
        and z.g * z.mu >= z.ell
    ):
        runs = _split(z)
        if runs is not None:
            return Plan(z, scale, transposed, runs)
        t = z.m // 2
        fallback = ((0, t), (z.c // 2, 1), (z.c, t))
        return Plan(z, scale, transposed, fallback, 1)
    if (
        z.beta * z.q != z.m * z.c
        or min(z.c, z.q) <= 0
        or (z.c * z.ell // z.a) * z.mu >= z.ell
    ):
        return None
    if z.g < 0:
        return Plan(z, scale, transposed)
    p, r = divmod(z.q, z.unit)
    bad = max(0, z.m * z.g - z.beta * p)
    if bad and (not r or bad >= z.beta):
        raise ArithmeticError("unexpected shortage")
    return Plan(z, scale, transposed, (), bad, z.unit - r if bad else 0)


def optimum(A, B, a, b):
    """Return an optimal indexed packing on supported boards, or None."""
    z = normalize(A, B, a, b, 1)
    for transposed in (False, True):
        W, H = (z.H, z.W) if transposed else (z.W, z.H)
        K = min((W % z.b) * (H % z.b), (-W % z.b) * (-H % z.b))
        n = (W * H - K) // (z.a * z.b)
        d = parameters(W, H, z.a, z.b, n)
        if d is None:
            continue
        top = analyze(d, gcd(a, b), transposed)
        if top:
            return top
        if top is False:
            lower = lower_plan(d, gcd(a, b), transposed)
            if lower and lower.removed == 1:
                return lower
    return None
