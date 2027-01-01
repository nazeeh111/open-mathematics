"""Construct the columns between two strictly opposed openings of height ab.

A tile has width b and height a. Its code is its start residue modulo b.
B has width a and height b. Its code is -1 minus its start residue modulo a.
Both lists are read from the bottom. An opening is specified by the counts
of A and B below it. The left and right exterior columns omit the opening,
which no tile crosses. The actual columns have one extra period of height.

opposed_spans works in polynomial time in the supplied bit length.
Only opposed_rows expands its output for small numerical instances.
"""

from bisect import bisect_left, bisect_right
from itertools import pairwise
from math import gcd
from typing import NamedTuple


class Span(NamedTuple):
    """Each column in [lo,hi) has bottom, copies of label, then top."""

    lo: int
    hi: int
    bottom: tuple[int, ...]
    label: int
    copies: int
    top: tuple[int, ...]


class _Incompatible(Exception):
    pass


def _require(condition):
    if not condition:
        raise _Incompatible


def _projections(row):
    return (tuple(p for p in row if p >= 0), tuple(~p for p in reversed(row) if p < 0))


def _bits(row, n):
    """A indices increase up, B indices increase down. The bit says B below A."""
    k = 0
    bits = []
    for p in row:
        if p < 0:
            k += 1
        else:
            bits.append([j >= n - k for j in range(n)])
    return bits


def _before(t, c, P):
    return t - (t - c) % P


def _after(t, c, P):
    return t + (c - t) % P


def _clocks(phases, step, modulus):
    inv = pow(step, -1, modulus)
    times = []
    t = 0
    for p in phases:
        t += step * (((p - t) * inv) % modulus)
        times.append(t)
    return times


class _Sweep:
    """Ordinary fixed-projection sweep on one of the two enlarged bands."""

    def __init__(self, a, b, D, AA, BB, left, right, i0, i1, j0, j1):
        self.P = P = a * b
        self.D = D
        self.A = AA[i0:i1]
        self.B = BB[j0:j1]
        self.u = len(self.A)
        self.v = len(self.B)
        self.left = [r[j0:j1] for r in left[i0:i1]]
        self.right = [r[j0:j1] for r in right[i0:i1]]
        inv = pow(b, -1, a)
        self.crt = [[p + b * (((q - p) * inv) % a) for q in self.B] for p in self.A]
        self.inf = (2 + self.u + self.v) * P + D + 1
        self.prefix = [[0 if z else -self.inf for z in r] for r in self.left]
        self.suffix = [[D if z else self.inf for z in r] for r in self.right]
        self.end = [[self.inf if z else D for z in r] for r in self.right]
        for i in range(self.u):
            for j in range(self.v):
                self._extend(i, j)
        # Earliest right-forced zero, travelling in the reverse graph.
        for i in reversed(range(self.u)):
            for j in reversed(range(self.v)):
                if self.right[i][j]:
                    continue
                t = self.end[i][j]
                if i + 1 < self.u:
                    t = min(t, self.end[i + 1][j])
                if j + 1 < self.v:
                    t = min(t, self.end[i][j + 1])
                self.end[i][j] = _before(t, self.crt[i][j], P)
        self._check_endpoints()

    def _extend(self, i, j):
        # Propagate true prefixes and suffixes, using whole eligible windows.
        p, s = self.prefix[i][j], self.suffix[i][j]
        if i:
            p = max(p, self.prefix[i - 1][j])
            s = min(s, self.suffix[i - 1][j])
        if j:
            p = max(p, self.prefix[i][j - 1])
            s = min(s, self.suffix[i][j - 1])
        c = self.crt[i][j]
        if p >= 0:
            self.prefix[i][j] = _after(p, c, self.P)
        if s <= self.D:
            self.suffix[i][j] = _before(s, c, self.P)

    def _positive(self, i, j, x):
        return x < self.prefix[i][j] or self.suffix[i][j] <= x

    def _check_endpoints(self):
        for i in range(self.u):
            for j in range(self.v):
                _require(self.left[i][j] == self._positive(i, j, -1))
                _require(self.right[i][j] == self._positive(i, j, self.D))

    def constrain(self, upper, X, Y, Z, W, F, G):
        """Add all pins that put arriving or departing rows on the exposed end."""
        for i in range(self.u):
            for j in range(self.v):
                # Local indices within the active intervals.
                t = i if upper else i - (self.u - len(F))
                h = j - (self.v - len(G)) if upper else j
                active_a = 0 <= t < len(F)
                active_b = 0 <= h < len(G)
                enter, leave = (active_b, active_a) if upper else (active_a, active_b)
                if enter:
                    until = Z[h] if upper else X[t]
                    if active_a and active_b:
                        until = min(until, F[t] + G[h])
                    self.prefix[i][j] = max(self.prefix[i][j], until)
                self._extend(i, j)
                if leave:
                    after = Y[t] if upper else W[h]
                    if active_a and active_b:
                        after = max(after, F[t] + G[h])
                    _require(self.prefix[i][j] <= after and self.suffix[i][j] > self.D)
        self._check_endpoints()

    def subword(self, x, i0, i1, j0, j1):
        """Extract an ordered sublist from the column at x."""
        result = []
        j = j1
        for i in range(i0, i1):
            while j > j0 and self._positive(i, j - 1, x):
                j -= 1
                result.append(~self.B[j])
            result.append(self.A[i])
        result.extend(~self.B[k] for k in reversed(range(j0, j)))
        return result


def _bounds(F, G, N, P, early, late, rows):
    """Exposed-side release times and period allowances for the F direction."""
    E = early.prefix
    L = late.end
    u, U, alpha, cap = [], [], [], []
    for i, t in enumerate(F):
        if rows:
            ii = i + late.u - len(F)
            e = E[i][: -len(G)]
            l = L[ii][len(G) :]
        else:
            jj = i + late.v - len(F)
            e = [row[i] for row in E[: -len(G)]]
            l = [row[jj] for row in L[len(G) :]]
        u.append(max(0, max(e, default=0) - t))
        U.append(min(l, default=late.inf) - t)
        alpha.append(max(0, -((G[0] - u[-1]) // P)))
        cap.append(min(N, (U[-1] - G[-1]) // P))
    return u, U, alpha, cap


def _path(a, b, D, F, G, total_r, total_s, lower, upper):
    """Return the motion of the central block as a list of clock vertices."""
    R = S = 0
    path = [(R, S)]
    active_s = sorted(set(G))
    for i, r in enumerate(F):
        if R < r:
            _require(r % a == 0)
            R = r
            path.append((R, S))
        if i + 1 < len(F) and F[i + 1] == r:
            continue
        j = bisect_left(F, r)
        _require(S <= min(upper[j : i + 1]))
        goal = max(lower[j : i + 1])
        if i + 1 == len(F):
            goal = total_s
        _require(goal <= total_s)
        if S < goal:
            _require(goal % b == 0)
            path.extend((R, z) for z in active_s if S < z < goal)
            S = goal
            path.append((R, S))
    if R < total_r:
        _require(total_r % a == 0)
        R = total_r
        path.append((R, S))
    _require(R == total_r and S == total_s and R + S == D)
    return path


def _visits(path, axis, active):
    first, last = {}, {}
    for v in path:
        first.setdefault(v[axis], sum(v))
        last[v[axis]] = sum(v)
    return [first[t] for t in active], [last[t] for t in active]


def _fill(a, b, D, left, right, start, end, swap=True):
    A, B = _projections(left)
    p, q = start
    r, s = end
    P = a * b
    F = _clocks(A[p:r], a, b)
    G = _clocks(B[len(B) - q : len(B) - s], b, a)
    remain = D - F[-1] - G[-1]
    extra_r = a * ((remain * pow(a, -1, b)) % b)
    extra_s = b * ((remain * pow(b, -1, a)) % a)
    N = (remain - extra_r - extra_s) // P
    _require(N >= 0)
    L = _bits(left, len(B))
    T = _bits(right, len(B))
    low = _Sweep(a, b, D, A, B, L, T, 0, r, len(B) - q, len(B))
    high = _Sweep(a, b, D, A, B, L, T, p, len(A), 0, len(B) - s)
    u, U, alpha, acap = _bounds(F, G, N, P, high, low, True)
    _, _, beta, bcap = _bounds(G, F, N, P, low, high, False)
    _require(max(alpha) <= min(bcap) and max(beta) <= min(acap))
    if max(beta) > min(bcap):
        # Exchange tile roles and turn the stack upside down.
        _require(swap)

        def reflect(row):
            return tuple(~z for z in reversed(row))

        def move(port):
            return len(B) - port[1], len(A) - port[0]

        other = _fill(
            b, a, D, reflect(left), reflect(right), move(start), move(end), False
        )
        return [
            Span(z.lo, z.hi, reflect(z.top), ~z.label, z.copies, reflect(z.bottom))
            for z in other
        ]
    shift = P * max(beta)
    lower = [G[-1] + P * h if P * h > shift else t for t, h in zip(u, alpha)]
    upper = [G[0] + P * h if P * h < shift else t for t, h in zip(U, acap)]
    G = [g + shift for g in G]
    path = _path(a, b, D, F, G, F[-1] + extra_r, D - F[-1] - extra_r, lower, upper)
    X, Y = _visits(path, 0, F)
    Z, W = _visits(path, 1, G)
    low.constrain(False, X, Y, Z, W, F, G)
    high.constrain(True, X, Y, Z, W, F, G)

    changes = {
        c
        for sweep in (low, high)
        for matrix in (sweep.prefix, sweep.suffix)
        for row in matrix
        for c in row
        if 0 < c < D
    }
    result = []
    for (R, S), (R1, S1) in pairwise(path):
        x = R + S
        stop = R1 + S1
        # Strictly inside a step all active indices use its two endpoints.
        rlo = bisect_right(F, R)
        rhi = bisect_left(F, R1)
        slo = bisect_left(G, S1)
        shi = bisect_right(G, S)
        if R == R1:
            label, copies = R % b, b - (rlo - rhi)
        else:
            label, copies = ~(S % a), a - (shi - slo)
        cuts = sorted({x, stop, *(c for c in changes if x < c < stop)})
        for t, t1 in pairwise(cuts):
            bottom = tuple(low.subword(t, 0, p + rlo, slo, q))
            top = tuple(high.subword(t, rhi, high.u, 0, len(B) - q + shi))
            result.append(Span(t, t1, bottom, label, copies, top))
    return result


def _contacts(a, b, x, row, port=None):
    c = 0
    tiles = {}
    for index, k in enumerate(row):
        if port is not None and index == sum(port):
            c += a * b
        w, h, p = (b, a, k) if k >= 0 else (a, b, ~k)
        tiles[c] = (x - (x - p) % w, c, w, h)
        c += h
    return tiles


def check_columns(a, b, D, left, right, start, end, columns):
    """Check all interval adjacencies against literal tile origin coordinates."""
    if len(columns) != D:
        return False
    u, v = _projections(left)
    H = a * b + a * len(u) + b * len(v)
    prev = _contacts(a, b, -1, left, start)
    for x in range(D + 1):
        if x == D:
            curr = _contacts(a, b, D, right, end)
        else:
            row = columns[x]
            if (
                any(type(k) is not int or not -a <= k < b for k in row)
                or sum(a if k >= 0 else b for k in row) != H
            ):
                return False
            curr = _contacts(a, b, x, row)
        if any(
            X + w > x and curr.get(y) != (X, y, w, h) for X, y, w, h in prev.values()
        ):
            return False
        if any(X < x and prev.get(y) != (X, y, w, h) for X, y, w, h in curr.values()):
            return False
        prev = curr
    return True


def _face(a, b, cut, lower, k, count, upper, H):
    """Return the nonrenewing intervals of a compressed stack at a cut."""
    y = 0
    out = []
    for label, n in [(c, 1) for c in lower] + [(k, count)] + [(c, 1) for c in upper]:
        if label is None:
            y += a * b
            continue
        _require(type(label) is int and -a <= label < b and type(n) is int and n > 0)
        if label >= 0:
            width, height, p = b, a, label
        else:
            width, height, p = a, b, ~label
        if cut % width != p:
            if out and out[-1][1] == y and out[-1][2] == label:
                out[-1] = (out[-1][0], y + n * height, label)
            else:
                out.append((y, y + n * height, label))
        y += n * height
    _require(y == H)
    return out


def _fits(a, b, D, left, right, start, end, spans):
    A, B = _projections(left)
    H = a * b + a * len(A) + b * len(B)
    x = 0
    prev = _face(a, b, 0, left[: sum(start)], None, 0, left[sum(start) :], H)
    for z in spans:
        _require(z.lo == x and z.lo < z.hi <= D and z.label is not None)
        _require(prev == _face(a, b, x, z.bottom, z.label, z.copies, z.top, H))
        x = z.hi
        prev = _face(a, b, x, z.bottom, z.label, z.copies, z.top, H)
    _require(x == D)
    _require(prev == _face(a, b, D, right[: sum(end)], None, 0, right[sum(end) :], H))


def _connect(a, b, D, left, right, start, end):
    """Return short records, preserving strict opposed-motion ranks."""
    if (
        not all(type(i) is int for i in (a, b, D))
        or not 2 <= a < b
        or gcd(a, b) != 1
        or D < 0
    ):
        raise ValueError("invalid sizes")
    for w, slot in ((left, start), (right, end)):
        if (
            type(w) not in (list, tuple)
            or not all(type(k) is int and -a <= k < b for k in w)
            or type(slot) not in (list, tuple)
            or len(slot) != 2
            or not all(type(h) is int and h >= 0 for h in slot)
            or sum(slot) > len(w)
            or sum(k >= 0 for k in w[: sum(slot)]) != slot[0]
        ):
            raise ValueError("invalid exterior words or opening ranks")
    A, B = _projections(left)
    if _projections(right) != (A, B) or len(A) >= b or len(B) >= a:
        raise ValueError("wrong projection or length")
    if (start[0] - end[0]) * (start[1] - end[1]) >= 0:
        raise ValueError("requires strictly opposed openings")

    if start[0] < end[0]:
        spans = _fill(a, b, D, left, right, start, end)
    else:

        def invert(s):
            return len(A) - s[0], len(B) - s[1]

        other = _fill(a, b, D, left[::-1], right[::-1], invert(start), invert(end))
        spans = [
            Span(z.lo, z.hi, z.top[::-1], z.label, z.copies, z.bottom[::-1])
            for z in other
        ]
    _fits(a, b, D, left, right, start, end, spans)
    return spans


def opposed_spans(a, b, D, left, right, start, end):
    """Compressed strip or None for inconsistent data, including malformed inputs."""
    try:
        return _connect(a, b, D, left, right, start, end)
    except (_Incompatible, ValueError):
        return None


def opposed_rows(a, b, D, left, right, start, end):
    """Expand an opposed solution on an explicit-size board.

    Invalid sizes, lists, or ranks raise ValueError. Incompatible orders return
    None. A width of zero checks the direct join. Use opposed_spans if the
    width or number of tiles in a column may be large.
    """
    try:
        spans = _connect(a, b, D, left, right, start, end)
    except _Incompatible:
        return None
    cols = []
    for z in spans:
        word = z.bottom + (z.label,) * z.copies + z.top
        cols.extend([word] * (z.hi - z.lo))
    if not check_columns(a, b, D, left, right, start, end, cols):
        raise ArithmeticError("constructed columns disagree")
    return cols
