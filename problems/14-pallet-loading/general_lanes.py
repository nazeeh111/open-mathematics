"""Width bounds from scheduling identical rows of tiles.

The original five arguments are the two board lengths, two tile sides
and tile count. All positive answers include a directly addressable
layout in gcd-normalized units. Board axes keep their supplied order.
See staggered-rows.tex for the hypotheses and the unresolved range.
"""

from dataclasses import dataclass
from math import gcd

from cyclic import Grid, normalized


def _find(limit, predicate):
    """First satisfying index, for an increasing Boolean predicate."""
    lo, hi = 0, limit
    while lo < hi:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def _packet(r, s, h, x, y, n, last, i, j):
    """One packet in a collection with incoming shift x and outgoing y."""
    L, m = s + 1, n - 1
    if i < r - 1:
        # A^(lL-x) B^s A^...
        b = (i + 1) * L - x
        return b <= j < b + s, min(s, max(0, j - b)), int(j < b)
    i -= r - 1
    if i < m * (m + 1) // 2:
        # X groups, indexed 0 through m-1, lengths m,m-1,...,1.
        def count(k):
            return k * (2 * m - k + 1) // 2

        l = _find(m, lambda k: count(k + 1) > i)
        b = l * L
        if j < b:
            return False, 0, n - j // L
        if j < b + s:
            return True, j - b, 1 + i - count(l)
        return False, s, int(j < r * L - x - 1)
    i -= m * (m + 1) // 2
    if i < n - int(last):
        # Z groups, in decreasing order.
        l = m - i
        c = (n - l) * h - x
        u = r if l == m else l + 1
        b = l * L
        w = u * L - h + c
        if j < b:
            return False, 0, n - j // L
        if j < b + c:
            return True, j - b, n - l
        if j < w:
            return False, c, n - l
        if j < w + s - c:
            return True, c + j - w, m - l
        return False, s, max(1, n + 1 - (j + h + 1) // L)
    i -= n - int(last)

    # Y groups, indexed 2 through r, lengths 1,2,...,m,m,...
    def count(k):
        a = min(m, k)
        return a * (a + 1) // 2 + (k - a) * m

    l = 2 + _find(r - 1, lambda k: count(k + 1) > i)
    b = l * L - h
    if j < b:
        return False, 0, n + int(not last and j < L - y)
    if j < b + s:
        return True, j - b, n - min(m, l - 1) + i - count(l - 2)
    return False, s, max(1, n + 1 - (j + h + 1) // L)


def _params(f, s):
    r, v = divmod(f - 1, s + 1)
    return r + 1, s - v


def track_lower(f, s, t):
    """Necessary budget by interval coloring. This formula also allows e=0,1."""
    c, e = divmod(f, s + 1)
    return -(-s * t // ((c + 1) * s + max(0, e - 1)))


def _bridge(r, s, h, d, g, lane, job):
    if not lane:
        return job < s, min(job, s), 0
    K = r + 1
    k = _find(g, lambda i: K * ((i + 1) * d // g) - (i + 1) >= lane)
    before, rem = divmod(k * d, g)
    n, after = divmod(d + rem, g)
    i = lane - 1 - (K * before - k)
    x, y = (h * rem) // g, (h * after) // g
    B, prior, offset = _packet(r, s, h, x, y, n, k + 1 == g, i, job)
    return B, prior, before + offset


def _tri(k):
    return k * (k + 1) // 2 if k > 0 else 0


def _interval(lo, hi, c, e, off, step):
    """Sum (c+ei)(off+step*i) for lo<=i<hi."""
    if hi <= lo:
        return 0
    i = _tri(hi - 1) - _tri(lo - 1)
    v = (hi * (hi - 1) * (2 * hi - 1) - lo * (lo - 1) * (2 * lo - 1)) // 6
    return c * off * (hi - lo) + (c * step + e * off) * i + e * step * v


@dataclass(frozen=True, slots=True)
class _Chain:
    r: int
    s: int
    h: int
    g: int
    n: int

    @property
    def last(self):
        return (self.n - 1) * self.r + self.g - 1 - (self.n - 1) * self.g // self.n

    @property
    def d(self):
        return (self.r + 1) * self.g - self.n

    def Z(self, c):
        if c < 0:
            return 0
        if c > self.last:
            return self.g
        if c == self.last:
            return self.g - 1
        b, i = divmod(c, self.r)
        return min(b * self.g // self.n + i, (b + 1) * self.g // self.n)

    def sum_z(self, lo, hi, off=1, step=0):
        """Sum Z(k)(off+step*k) on a window of at most 2r+1 entries."""
        r, g, n = self.r, self.g, self.n
        lo = max(lo, 0)
        if hi <= lo:
            return 0
        v = 0
        edge = self.last
        if hi > edge:
            v += _interval(max(lo, edge + 1), hi, g, 0, off, step)
            if lo <= edge:
                v += (off + step * edge) * (g - 1)
            hi = edge
        while lo < hi:
            b = lo // r
            base = b * g // n
            plateau = (b + 1) * g // n
            knee = b * r + plateau - base
            limit = min(hi, (b + 1) * r)
            v += _interval(lo, min(knee, limit), base - b * r, 1, off, step)
            v += _interval(max(knee, lo), limit, plateau, 0, off, step)
            lo = limit
        return v

    def left(self, c):
        """Lane count before layer c, including the prefix."""
        r = self.r
        v = (
            self.sum_z(c - r, c + 1, r + 1 - c, 1)
            + self.sum_z(c + 1, c + r + 1, r + 1 + c, -1)
            - self.Z(c)
        )
        return v - c - max(0, (min(c, self.last) - 1) // r)

    def at(self, lane, job):
        r, s, h, g, n, last = self.r, self.s, self.h, self.g, self.n, self.last
        L, eta = s + 1, (r + 1) * h - s
        height = L * L
        first = self.left(0)
        if lane < first:
            ell = _find(r, lambda j: self.sum_z(1, r - j, r - j, -1) < first - lane)
            start = ell * L
            if job < start:
                return False, 0, self.sum_z(1, r - job // L + 1)
            if job < start + s:
                before = first - self.sum_z(1, r - ell + 1, r - ell + 1, -1)
                return True, job - start, lane - before
            return False, s, 0
        end_layers = self.left(last + 1)
        if lane >= end_layers:
            rank = lane - end_layers
            endsize = last - (n - 1) * r + 1

            def suffix(j):
                return g * j - self.sum_z(last + 1 - j, last + 1) - int(j >= endsize)

            def end(j):
                return (
                    g * _tri(j)
                    - self.sum_z(last + 1 - j, last + 1, j - last, 1)
                    - max(0, j - endsize + 1)
                )

            ell = 1 + _find(r, lambda j: end(j + 1) > rank)
            start = ell * L - h
            if job < start:
                return False, 0, self.d
            if job < start + s:
                return True, job - start, self.d - end(ell) + rank
            return False, s, self.d - suffix((job + h + 1) // L)
        c = _find(last + 1, lambda a: self.left(a + 1) > lane)
        lane -= self.left(c)
        b = min(n - 1, c // r)
        phase = c - b * r
        z0, z1 = self.Z(c), self.Z(c + 1)
        z = z1 - z0
        x = (b + int(phase > 0)) * h - (z0 * h * n + g - 1) // g
        y = (b + 1) * h - (z1 * h * n + g - 1) // g
        middle = bool(phase and c < last)
        left_cut = x if not phase else 0

        def Xcount(j):
            return (
                self.sum_z(c + r + 2 - j, c + r + 2)
                - j * z1
                - int(c < last and phase < j)
            )

        def Ycount(j):
            return j * z0 - self.sum_z(c - j, c) - int(c and (c - 1) % r < j)

        def total(j):
            return j * z + Xcount(j) + Ycount(j) + int(middle and phase < j)

        left = total(r) - lane
        ell = _find(r, lambda j: total(j + 1) >= left)
        slot = total(ell + 1) - left
        xa = Xcount(ell + 1) - Xcount(ell)
        yb = Ycount(ell + 1) - Ycount(ell)
        beforeX = min(xa, max(0, slot - yb - z))
        beforeY = min(yb, slot)
        beforeZ = z * int(slot > yb)
        cut = (r - ell) * h - (eta if ell < phase else left_cut)
        mcut = (r - phase) * h + y
        special = c == last and ell == phase
        if slot < yb:
            kind = "Y"
            i = j = (ell + 1) * L - h
            w = s
        elif z and slot == yb:
            kind = "Z"
            i = ell * L - (x if special else 0)
            j = (ell + 1) * L - h
            w = cut
        elif slot < yb + xa + z:
            kind = "X"
            i = j = ell * L
            w = s
        else:
            kind = "M"
            i, j, w = phase * L - x, phase * L - y, mcut
        prior = min(w, max(0, job - i)) + min(s - w, max(0, job - j - w))
        wide = i <= job < i + w or j + w <= job < j + s
        time = job * L + prior
        # Earlier layers' top exits, summed over a sliding window.
        answer = self.sum_z(c - r, c + 1) - max(0, (c - 1) // r)
        # Entries from the preceding layer or prefix.
        alpha, beta = time // height, (time + h * L) // height
        if ell > alpha:
            answer += Xcount(ell + 1) - Xcount(alpha + 1) - beforeX
            answer += z * (ell - alpha) - beforeZ
        if ell >= beta:
            answer += Ycount(ell + 1) - Ycount(beta) - beforeY
        if c == last and (phase < ell or (phase == ell and not beforeZ)):
            answer -= int(phase * height - x * L <= time < phase * height)
        if ell == r - 1 and z and not beforeZ:
            answer += int(time < r * height - h * L + cut * (L + 1))
        if middle and phase <= ell:
            answer += int(time < phase * height - x * L)
        # Exits to a later layer or the top.
        alpha, beta = (time + 1) // height, (time + h * L + 1) // height - 1
        answer += Xcount(r) - Xcount(max(ell + 1, alpha))
        answer += Ycount(r) - Ycount(max(ell + 1, beta))
        answer += z * (r - max(ell + 1, beta))
        if ell >= alpha:
            answer += beforeX
        if ell >= beta:
            answer += beforeY + beforeZ
        if not ell and beforeZ:
            answer += int(time < cut * (L + 1))
        if middle and phase > ell:
            answer += int(time < (phase + 1) * height - y * L - 1)
        # Crossings internal to this layer.
        if ell and kind == "X" and z:
            answer += int(time < ell * height + cut * (L + 1))
        if kind == "M" and z:
            answer += int(time < phase * height - y * L + mcut * (L + 1))
        if ell < r - 1 and kind in ("Y", "Z") and z:
            answer += int(time < (ell + 1) * height - h * L + cut * (L + 1))
        return wide, prior, answer


def _square(r, s, h, lane, job):
    """Block for s >= (r+1)h with (r+1)^2-1 lanes and r+1 extra widths."""
    count = _tri(r)
    last = 2 * count + r - 1
    L = s + 1
    if lane >= count + r:
        v = last - lane
        j = _find(r, lambda k: _tri(r - k - 1) < count - v)
        k = r - j
        b = k * L - h
        if job < b:
            return False, 0, r + 1
        if job < b + s:
            return True, job - b, r + 1 - _tri(k) + lane - count - r
        return False, s, r + 1 - (job + h + 1) // L
    if lane < count:
        j = _find(r, lambda k: _tri(r - k - 1) < count - lane)
        b = j * L
        if job < b:
            return False, 0, r - job // L
        if job < b + s:
            return True, job - b, lane - count + _tri(r - j)
        return False, s, 0
    j = r - 1 - (lane - count)
    k = (r - j) * h
    start = j * L
    final = (j + 1) * L - h
    if job < start:
        return False, 0, r - job // L
    if job < start + k:
        return True, job - start, r - j
    if job < final + k:
        return False, k, r - j
    if job < final + s:
        return True, job - final, r - j - 1
    return False, s, r + 1 - (job + h + 1) // L


def _cubic(n):
    return n * (n + 1) * (n + 2) // 6 if n > 0 else 0


def _rect(a, b, j, t, c, linear=False):
    """Sum (i-v+c)_+ or count i-v+c>0 for a<=v<b, j<=i<t."""
    if a >= b or j >= t:
        return 0
    E = _tri if linear else _cubic
    return E(t - 1 - a + c) - E(j - 1 - a + c) - E(t - 1 - b + c) + E(j - 1 - b + c)


def _strict(K, h, J, g, extra, lane, job):
    """Budget Kg+extra and K times that minus g lanes. 2<=g<=K."""
    r = K - 1
    s = K * h + J
    L = s + 1
    ht = L * L
    bands = ((0, 1, 1, K), (1, g, 0, K), (K, K + 1, r - extra, r))

    def index(m):
        z = sum(_rect(a, b, j, t, m) - _rect(a, b, j, t, m - K) for a, b, j, t in bands)
        return z + max(0, min(m, K + 1)) - max(0, min(m, g)) - int(m > K)

    m = _find(2 * K + r + 1, lambda p: index(p - r + 1) > lane) - r
    lane -= index(m)

    def total(first, last, lo, hi):
        if first >= last or lo >= hi:
            return 0
        return sum(
            _rect(max(a, lo), min(b, hi), j, t, m - first + 1, True)
            - _rect(max(a, lo), min(b, hi), j, t, m - last + 1, True)
            for a, b, j, t in bands
        )

    def X(start, end):
        return total(max(0, start), min(K, end), m + 1, K + 1)

    def Y(start, end):
        return total(max(0, start), min(K, end), 0, m)

    def splits(start, end, top=False):
        if not (0 <= m < g or m == K):
            return 0
        lo, hi = (r - extra, r) if m == K else (int(m == 0 and top), K if top else r)
        return max(0, min(end, hi) - max(start, lo))

    def lanes_above(first):
        return (
            X(first, K)
            + Y(first, K)
            + splits(first, K)
            + int(1 <= m < K and m >= first)
        )

    i = _find(K, lambda j: lanes_above(j + 1) <= lane)
    slot = lane - lanes_above(i + 1)
    split = splits(i, i + 1)
    nx = X(i, i + 1)
    ny = Y(i, i + 1)
    beforeX = min(nx, max(0, slot - split))
    beforeY = min(ny, max(0, slot - nx - split))
    special = slot == 0 and split
    mid = slot == split + nx + ny
    single = 1 <= m < g and i == m - 1
    cut = (r - i) * h + int(i < m) * J if m != K else (r - extra + r - i) * h + J
    c = (K - m) * h
    p0 = m * L - h - min(g, m) * J
    p1 = p0 - int(m < g) * J
    if special:
        a = i * L
        b = p1 if single else (i + 1) * L - h
        w = cut
    elif mid:
        a = p0
        b = i * L - h
        w = c if m < g else s
    else:
        a = b = i * L - int(slot >= split + nx) * h
        w = s
    prior = min(w, max(0, job - a)) + min(s - w, max(0, job - b - w))
    wide = a <= job < a + w or b + w <= job < b + s
    time = job * L + prior
    offset = sum(_rect(a, b, j, t, m - r, True) for a, b, j, t in bands) + int(m > K)
    # X,Y starts and ends for later or earlier groups, and current cut.
    xx = time // ht + 1
    yy = (time + h * L) // ht + 1
    offset += X(xx, i) + Y(yy, i) + splits(xx, i, True)
    offset += (nx - beforeX) * int(time < i * ht) + (ny - beforeY) * int(
        time < i * ht - h * L
    )
    xx = (time + 1) // ht
    yy = (time + h * L + 1) // ht
    offset += (
        X(max(i + 1, xx), K) + Y(max(i + 1, yy), K) + splits(max(i + 1, yy), K, True)
    )
    offset += beforeX * int(time < (i + 1) * ht - 1) + beforeY * int(
        time < (i + 1) * ht - h * L - 1
    )
    # An ordinary split entering this very lane.
    if special and not single and (m < K or i < r - 1):
        offset -= int(time < (i + 2) * ht - h * L - 1)
        offset += int(time < (i + 1) * ht - h * L + cut * (L + 1))
    # Through the active ordinary level under consideration.
    if splits(i, i + 1, True):
        if special:
            offset += int(time < i * ht)
        elif slot < split + nx:
            offset += int(time < i * ht + cut * (L + 1))
        else:
            offset += int(time < i * ht - h * L + (cut + h) * (L + 1))
    # The unique exceptional track.
    if m == 0:
        offset += int(i == 0 and not special and time < r * h * (L + 1))
    elif 1 <= m < K:
        if i >= m:
            offset += int(time < p0 * L)
        elif single and special:
            offset += int(time < p1 * L + (c + J) * (L + 1))
        else:
            offset += int(time < p1 * L + s * (L + 1))
    elif m == K:
        if i == r or (i == r - 1 and special):
            offset += int(time < (r * L - h) * L + ((K - extra) * h + J) * (L + 1))
        else:
            offset += 1
    return wide, prior, offset


def ceil_div(a, b):
    return -(-a // b)


def _necessary(K, s, h, t):
    r, L = K - 1, s + 1
    bound = max(
        ceil_div(s * t, K * s - h), ceil_div((r * L + 1) * t, r * (K * L - h + 1))
    )
    if s > K * h:
        bound = max(bound, ceil_div((K * s - 1) * t, K * (K * s - h - 1)))
    return bound


def _above(K, h, J, lane, job, t):
    """One direct address in Section 8, including the last partial block."""
    s = K * h + J
    top = K * K + (K * J - 1) // h
    size = K * (top - 1)
    whole, tail = divmod(t, size)
    group, i = divmod(lane, size)
    start = group * top
    d = top if group < whole else ceil_div((K * s - 1) * tail, K * (K * s - h - 1))
    g = ceil_div(K * h * d, K * s - 1)
    if d > K * g:
        B, prior, e = _strict(K, h, J, g, d - K * g, i, job)
        return B, prior, start + e
    batch, i = divmod(i, K * K - 1)
    if batch < d // K:
        B, prior, e = _square(K - 1, s, h, i, job)
    else:
        B, prior, e = _bridge(K - 1, s, h, d % K, 1, i, job)
    return B, prior, start + batch * K + e


def _sufficient(K, s, h, t):
    r, eta = K - 1, K * h - s
    if 0 < -K * eta <= r * h + 1:
        v = K * K + (-K * eta - 1) // h
        whole, tail = divmod(t, K * (v - 1))
        return whole * v + ceil_div((K * s - 1) * tail, K * (K * s - h - 1))
    if eta <= 0:
        return ceil_div(K * t, K * K - 1)
    if h <= r * eta:
        return ceil_div(s * t, K * s - h)
    c = ceil_div(eta, h - r * eta)
    z = r * c + 1
    return ceil_div((K * z - c) * t, K * (K * z - c) - z)


@dataclass(frozen=True, slots=True)
class Schedule:
    """Guaranteed geometric and necessary budgets for f A's and s B's."""

    f: int
    s: int
    t: int

    def __post_init__(self):
        if not all(type(v) is int and v > 0 for v in (self.f, self.s, self.t)):
            raise ValueError("expected positive integers")
        r, h = _params(self.f, self.s)
        if r < 2 or not 1 <= h < self.s:
            raise ValueError("expected f=r(s+1)-h, r>=2, 1<=h<s")

    @property
    def lower(self):
        r, h = _params(self.f, self.s)
        return _necessary(r + 1, self.s, h, self.t)

    @property
    def d(self):
        r, h = _params(self.f, self.s)
        return _sufficient(r + 1, self.s, h, self.t)

    @property
    def g(self):
        r, _ = _params(self.f, self.s)
        return min(self.d, (r + 1) * self.d - self.t)

    def at(self, lane, job):
        """Read (is B, count of preceding B's, left offset)."""
        if not (
            type(lane) is int
            and type(job) is int
            and 0 <= lane < self.t
            and 0 <= job < self.f + self.s
        ):
            raise IndexError("outside the schedule")
        r, h = _params(self.f, self.s)
        s, d, g, K = self.s, self.d, self.g, r + 1
        eta = K * h - s
        if 0 < -K * eta <= r * h + 1:
            return _above(K, h, -eta, lane, job, self.t)
        if eta <= 0:
            group, i = divmod(lane, K * K - 1)
            full, rem = divmod(d, K)
            if group < full:
                B, prior, off = _square(r, s, h, i, job)
            else:
                B, prior, off = _bridge(r, s, h, rem, 1, i, job)
            return B, prior, group * K + off
        if d <= r * g:
            return _bridge(r, s, h, d, g, lane, job)
        n = K * g - d
        if g <= r * n + 1:
            return _Chain(r, s, h, g, n).at(lane, job)
        c = ceil_div(eta, h - r * eta)
        repeats = g - r * n
        G = r * c + 1
        D = K * G - c
        length = K * D - G
        group, i = divmod(lane, length)
        if group < repeats:
            B, prior, off = _Chain(r, s, h, G, c).at(i, job)
            return B, prior, group * D + off
        B, prior, off = _Chain(r, s, h, g - G * repeats, n - c * repeats).at(
            lane - length * repeats, job
        )
        return B, prior, D * repeats + off

    def coordinates(self, lane, job, a, b, U, delta=1):
        """Read one packet in the supplied units."""
        if not (0 < a < b and self.s * (b - a) < a and U > 0 and delta > 0):
            raise ValueError("require 0<s(b-a)<a and U,delta>0")
        B, prior, h = self.at(lane, job)
        return (
            lane * U + h * delta,
            job * a + prior * (b - a),
            U + int(B) * delta,
            b if B else a,
        )


@dataclass(frozen=True, slots=True)
class Plan:
    """Width refers to input axis 0 if transpose=False, else axis 1."""

    a: int
    b: int
    p: int
    q: int
    schedule: Schedule
    transpose: bool

    @property
    def delta(self):
        return self.p * self.a - self.q * self.b

    @property
    def count(self):
        z = self.schedule
        return z.t * (z.f * self.q + z.s * self.p)

    @property
    def height(self):
        z = self.schedule
        return z.f * self.a + z.s * self.b

    @property
    def lower(self):
        """Necessary width for this count and this compacted height.

        Only plans satisfying the pricing conditions carry lower bounds.
        A manually assembled positive witness need not satisfy them.
        """
        z = self.schedule
        if not (
            self.p > self.q > 0
            and gcd(self.p, self.q) == 1
            and self.p * (z.f - 1) < self.q * z.f
            and 0 < (z.f - 1) * (self.b - self.a) < self.a
            and self.delta > 0
            and self.p * z.lower * self.delta
            <= self.b + pow(self.q, -1, self.p) * self.delta
        ):
            raise ValueError("the plan certifies no necessary width")
        return self.schedule.t * self.q * self.b + self.schedule.lower * self.delta

    @property
    def upper(self):
        """Width of a certified layout, in normalized units."""
        return self.schedule.t * self.q * self.b + self.schedule.d * self.delta

    @property
    def minimum(self):
        """Exact width at the compacted height only, or None without a proof."""
        try:
            width = self.lower
        except ValueError:
            return None
        return width if width == self.upper else None

    def packet(self, lane, job):
        """One packet grid in the supplied axes and normalized units."""
        x, y, w, height = self.schedule.coordinates(
            lane, job, self.a, self.b, self.q * self.b, self.delta
        )
        width = self.b if height == self.a else self.a
        count = w // width
        if self.transpose:
            return Grid(y, x, height, width, 1, count)
        return Grid(x, y, width, height, count, 1)

    def tile(self, index):
        """One tile in the supplied axes and normalized units."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("outside the layout")
        z = self.schedule
        i, j = divmod(index, z.f * self.q + z.s * self.p)

        def after(k):
            B, prior, _ = z.at(i, k)
            return self.q * (k + 1) + (self.p - self.q) * (prior + int(B))

        k = _find(z.f + z.s, lambda a: after(a) > j)
        within = j - after(k - 1) if k else j
        g = self.packet(i, k)
        if self.transpose:
            return Grid(g.x, g.y + g.h * within, g.w, g.h, 1, 1)
        return Grid(g.x + g.w * within, g.y, g.w, g.h, 1, 1)


def thresholds(A, B, u, v, n):
    """Return zero, one or two plans for the supplied target and board."""
    W, H, a, b, _ = normalized(A, B, u, v, n)
    a, b = sorted((a, b))
    if a == b:
        return ()
    out = []
    for height, flip in ((H, False), (W, True)):
        m, rem = divmod(height, a)
        s = rem // (b - a)
        f = m - s
        if not (f > s >= 1 and (f - 1) * (b - a) < a):
            continue
        r, h = _params(f, s)
        if not (r >= 2 and 1 <= h < s):
            continue
        x = n * a // (f * a + s * b)
        y, rem = divmod(n - f * x, s)
        if rem or not (0 < x < y and (f - 1) * y < f * x):
            continue
        t = gcd(x, y)
        p, q = y // t, x // t
        plan = Plan(a, b, p, q, Schedule(f, s, t), flip)
        if plan.delta <= 0:
            continue
        next_row = (b + pow(q, -1, p) * plan.delta) // p
        if plan.schedule.lower * plan.delta <= next_row:
            out.append(plan)
    return tuple(out)


def verify(A, B, u, v, n, witness):
    """Validate a layout descriptor analytically, without expanding lanes."""
    W, H, a, b, _ = normalized(A, B, u, v, n)
    if type(witness) is not Plan or type(getattr(witness,"transpose",None)) is not bool:
        return False
    x = witness
    if not all(hasattr(x,k) for k in ("a","b","p","q","schedule")):
        return False
    if not all(type(i) is int and i > 0 for i in (x.a, x.b, x.p, x.q)):
        return False
    if type(x.schedule) is not Schedule or not x.a < x.b:
        return False
    try:
        Schedule.__post_init__(x.schedule)
    except (AttributeError,TypeError,ValueError):
        return False
    if x.transpose:
        W, H = H, W
    return (
        (x.a, x.b) == tuple(sorted((a, b)))
        and x.delta > 0
        and x.schedule.s * (x.b - x.a) < x.a
        and x.count >= n
        and x.height <= H
        and x.upper <= W
    )


@dataclass(frozen=True, slots=True)
class Decision:
    fits: bool
    witness: Plan | None
    upper: int | None


def decide(A, B, u, v, n):
    """Decide a recognized request. None is inconclusive."""
    W, H, _, _, _ = normalized(A, B, u, v, n)
    for plan in thresholds(A, B, u, v, n):
        width = H if plan.transpose else W
        if width < plan.lower:
            return Decision(False, None, n - 1)
        if width >= plan.upper:
            return Decision(True, plan, None)
    return None
