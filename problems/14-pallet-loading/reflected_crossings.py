"""Indexed access for the reflected crossing construction, using Python integers.

For five positive integer inputs, decide(A,B,a,b,n) returns a Packing,
False for a proved rejection, or None when these tests are inconclusive.
Packing.tile(rank) gives x, y, width, height on the original pallet.
Packing.grid and Packing.crossing use the reduced dimensions and chosen axes.

    >>> board = decide(31127035, 349546, 4621, 4591, 512860)
    >>> (board.R, board.T, board.n)
    (21, 55, 512860)
    >>> board.table.cell(11, 28)
    (1, 27, 10, 2, 4)
    >>> decide(133989, 39565, 500, 197, 53820)
    False
    >>> decide(31739913120, 11994807704, 93331, 93026, 43849915136) is None
    True

ReflectedTable takes coprime 2 <= R < T meeting the quadratic test.
Its .cell(i,j) method uses one-based indices and returns
(entry, row prefix, column prefix, level, offset).  Both prefixes
exclude the entry.  No third-party packages are required.
"""

from functools import lru_cache
from math import comb, gcd


def clip(x, high):
    return min(high, max(0, x))


def choose(x, k):
    return comb(x, k) if x >= k else 0


def floor_moments(n, a, b, m, degree):
    """Sums of binom(i,r) binom(floor((a*i+b)/m),t), 0<=i<n."""
    assert n >= 0 and min(a, b) >= 0 and m > 0
    pairs = [(r, t) for r in range(degree + 1) for t in range(degree - r + 1)]
    chain = []
    while True:
        A, a = divmod(a, m)
        B, b = divmod(b, m)
        y = (a * (n - 1) + b) // m if n else 0
        chain.append((n, A, B, y))
        if not y:
            break
        n, a, b, m = y, m, m - b + a - 1, a
    out = None
    for n, A, B, y in reversed(chain):
        reduced = {}
        for r, t in pairs:
            sub = out[t - 1, r + 1] if t and y else 0
            reduced[r, t] = choose(n, r + 1) * choose(y, t) - sub
        if not A and not B:
            out = reduced
            continue
        out = {}
        # Expand binom(i,r) binom(A*i+B,w) in the binomial basis.
        differences = {}
        for r, t in pairs:
            total = 0
            for u in range(t + 1):
                w = t - u
                if (r, w) not in differences:
                    values = [
                        choose(i, r) * choose(A * i + B, w) for i in range(r + w + 1)
                    ]
                    coefficients = []
                    while values:
                        coefficients.append(values[0])
                        values = [
                            values[v + 1] - values[v] for v in range(len(values) - 1)
                        ]
                    differences[r, w] = coefficients
                total += sum(c * reduced[v, u] for v, c in enumerate(differences[r, w]))
            out[r, t] = total
    return out


def weighted_base(g, d, n, length):
    """Sum of binom(g+d-floor(i*length/n),d), clipping at zero above g."""
    if g < 0:
        return 0
    if n == length:
        return choose(g + d + 1, d + 1) - choose(g + d + 1 - n, d + 1)
    count = min(n, ((g + 1) * n + length - 1) // length)
    if d == 0:
        return count
    if count <= 8:
        return sum(choose(g + d - i * length // n, d) for i in range(count))
    moments = floor_moments(count, length, 0, n, d)
    return sum(
        (-1) ** t * choose(g + d - t, d - t) * moments[0, t] for t in range(d + 1)
    )


class GradeSizes:
    """Cumulative grade multiplicities by generating functions."""

    def __init__(self, q, sizes, *, dense_limit=None):
        self.q = q
        self.sizes = sizes
        self.bound = sizes[1] - 1 + (len(sizes) - 2) * (q - 1)
        # For a short grade range it is faster to tabulate coefficients.
        if dense_limit is None:
            dense_limit = 16 * len(sizes) ** 2
        self.short = []
        if self.bound < dense_limit:
            self.short = [[0] * (self.bound + 1) for _ in sizes]
            for g in range(self.bound + 1):
                self.short[0][g] = weighted_base(g, 0, sizes[0], sizes[1])
                self.short[1][g] = min(sizes[1], g + 1)
            for d in range(2, len(sizes)):
                running = 0
                for g in range(self.bound + 1):
                    running += self.short[d - 1][g]
                    if g >= q:
                        running -= self.short[d - 1][g - q]
                    sub = self.short[d - 2][g + 1 - q] if g + 1 >= q else 0
                    self.short[d][g] = running - sub
        self.through = lru_cache(maxsize=16384)(self._through)

    def _through(self, d, g):
        q = self.q
        if g < 0:
            return 0
        if g >= self.bound:
            return self.sizes[d]
        if self.short:
            return self.short[d][g]
        if d == 0:
            return weighted_base(g, 0, self.sizes[0], self.sizes[1])
        result = 0
        for base in (0, 1):
            depth = d - 2 + base
            for v in range(depth // 2 + 1):
                power = depth - 2 * v
                shift = (v + 1 - base) * (q - 1)
                coeff = (-1) ** (v + 1 - base) * choose(depth - v, v)
                for w in range(power + 1):
                    x = g - shift - q * w
                    if x < 0:
                        break
                    term = weighted_base(x, power, self.sizes[base], self.sizes[1])
                    result += coeff * (-1) ** w * choose(power, w) * term
        return result

    def at(self, d, g):
        return self.through(d, g) - self.through(d, g - 1)

    def locate(self, d, index, reverse=False):
        n = self.sizes[d]
        if not 1 <= index <= n:
            raise IndexError(index)
        target = n + 1 - index if reverse else index
        lo, hi = 0, self.bound
        while lo < hi:
            g = (lo + hi) // 2
            if self.through(d, g) >= target:
                hi = g
            else:
                lo = g + 1
        start = (n - self.through(d, lo)) if reverse else self.through(d, lo - 1)
        return lo, index - start


class ReflectedTable:
    def __init__(self, R, T, *, dense_limit=None):
        if not 2 <= R < T or gcd(R, T) != 1:
            raise ValueError("require 2<=R<T and gcd(R,T)=1")
        self.R, self.T = R, T
        self.q = (T + R - 1) // R
        self.z = self.q * R - T
        if R * R - T * self.z > 1:
            raise ValueError("quadratic criterion fails")
        sizes = [T, R]
        while sizes[-2] > (self.q - 1) * sizes[-1] + 1:
            small = self.q * sizes[-1] - sizes[-2]
            assert 0 < small < sizes[-1]
            sizes.append(small)
        self.sizes = list(reversed(sizes))
        self.depth = len(sizes) - 1
        self.grade = GradeSizes(self.q, self.sizes, dense_limit=dense_limit)
        self.nodes = 0

    def _prefix(self, r, row, k, column):
        # Each entry of work is a 2-by-2 integer matrix multiplying
        # a requested pair. Accumulate the constant part separately.
        # Coefficients of coincident descendants can cancel exactly.
        G = self.grade
        D = self.sizes
        q = self.q
        work = {(row, column): (1, 0, 0, 1)}
        first = second = 0
        self.nodes = 0

        def send(i, j, a, b, c, d):
            old = nxt.get((i, j))
            if old:
                a += old[0]
                b += old[1]
                c += old[2]
                d += old[3]
            if a or b or c or d:
                nxt[i, j] = (a, b, c, d)
            elif old:
                del nxt[i, j]

        for depth in range(self.depth, 0, -1):
            if not work:
                break
            self.nodes += len(work)
            neg = (self.depth - depth) % 2 == 0
            rd, cd = (depth - 1, depth) if neg else (depth, depth - 1)
            R, T = D[rd], D[cd]
            n = G.at(rd, r)
            s = k - r + (1 if neg else q)
            assert 1 <= s <= q
            nxt = {}
            if depth == 1:
                top = R - G.through(rd, r)
                left = G.through(cd, k - 1)
                for (i, j), (a, b, c, d) in work.items():
                    end = (left + j) * R
                    h = end - (R - top - i) * T
                    A = clip(h, T)
                    if neg:
                        if i < 1 or i > n:
                            A = T if i == 0 else 0
                        Q = clip(end - (R - top - clip(i - 1, n)) * T, R) if j else 0
                    else:
                        Q = clip(h, R) if j else 0
                    first += a * A + b * Q
                    second += c * A + d * Q
                break
            if neg:
                # Inclusive horizontal prefix, exclusive vertical prefix.
                h = k - q + 1
                m = G.at(depth - 2, h)
                top = G.through(depth - 1, k) - G.through(depth - 1, r)
                for (i, j), (a, b, c, d) in work.items():
                    u = clip(i - 1, n)
                    t = j - top - u + m
                    Q = R if j and t <= m else 0
                    real = 1 <= i <= n
                    if real:
                        A = (s - int(not j)) * R - Q
                        old = clip(j - top - i + m, m) if j else 0
                        send(i, old, -a, 0, -c, 0)
                    else:
                        A = T if i == 0 else 0
                    if j and 1 <= t <= m:
                        send(u, t, 0, real * a - b, 0, real * c - d)
                    first += a * A + b * Q
                    second += c * A + d * Q
                k = h
            else:
                # Both positive prefixes are inclusive.
                h = r - q + 1
                left = G.through(depth - 1, k - 1) - G.through(depth - 1, h - 1)
                m = G.at(depth - 2, h)
                for (i, j), (a, b, c, d) in work.items():
                    p = clip(i + left + j - n, m + 1)
                    if not j:
                        b = d = 0
                    first += (a + b * s) * T
                    second += (c + d * s) * T
                    send(p, j, -a - b, -b, -c - d, -d)
                r = h
            work = nxt
        return first, second

    def prefixes(self, i, j):
        # Inclusive row prefix and exclusive column prefix.
        if self.depth == 1:
            if not 1 <= i <= self.R or not 1 <= j <= self.T:
                raise IndexError((i, j))
            h = j * self.R - (self.R - i) * self.T
            return clip(h, self.T), clip(h - self.T, self.R)
        r, u = self.grade.locate(self.depth - 1, i, True)
        k, v = self.grade.locate(self.depth, j)
        s = 1 + k - r
        if s <= 0:
            return 0, 0
        if s > self.q:
            return self.T, self.R
        return self._prefix(r, u, k, v)

    def cell(self, i, j):
        A, Q = self.prefixes(i, j)
        P = self.prefixes(i, j - 1)[0] if j > 1 else 0
        h = A + Q
        s = (h + self.R - 1) // self.R
        return A - P, P, Q, s, s * self.R - h


class Packing:
    """One recognized, normalized last-width packing with its input transform."""

    def __init__(self, W, H, a, b, d, e, m0, n0, Z, R, T, scale, transpose):
        self.W, self.H, self.a, self.b = W, H, a, b
        self.R, self.T, self.d, self.e = R, T, d, e
        self.M, self.C = a * m0, b * n0
        self.Z = Z
        self.scale, self.transpose = scale, transpose
        self.table = ReflectedTable(R, T)
        self.mcount = (W - d * T) // b * m0
        self.ccount = (W + d * R) // a * n0
        self.n = R * self.mcount + T * self.ccount

    def crossing(self, i, j):
        """Two normalized horizontal cuts, followed by the two exclusive prefixes."""
        if i == 0 or j == 0:
            return 0, 0, 0, 0
        if i == self.R + 1 or j == self.T + 1:
            return self.W, self.W, self.T, self.R
        entry, P, Q, s, _ = self.table.cell(i, j)
        h = P + Q + entry
        y = s * self.a * self.b - h * self.d * self.Z - self.d * Q
        return y - self.d * entry, y, P, Q

    def grid(self, kind, i, j):
        """Normalized lower corner, counts and tile sides, including empty slots."""
        if kind == "M" and 1 <= i <= self.R and 0 <= j <= self.T:
            left = self.crossing(i, j)[1]
            right = self.crossing(i, j + 1)[0]
            return (
                left,
                (self.R - i) * self.M + j * self.C,
                (right - left) // self.b,
                self.M // self.a,
                self.b,
                self.a,
            )
        if kind == "C" and 0 <= i <= self.R and 1 <= j <= self.T:
            left = self.crossing(i, j)[0]
            right = self.crossing(i + 1, j)[1]
            return (
                left,
                (self.R - i) * self.M + (j - 1) * self.C,
                (right - left) // self.a,
                self.C // self.b,
                self.a,
                self.b,
            )
        raise IndexError((kind, i, j))

    def _first_crossing(self, band, index, target):
        """First cell whose preceding run ends after the requested position.

        For dimension stages from 1 on, all grades between the extreme
        ones are populated. Search the grades first, then the local rank.
        """
        table = self.table
        G = table.grade
        D = table.depth
        product = self.a * self.b
        gamma = self.d * self.Z
        horizontal = band == "M"
        rate = gamma + self.d * horizontal
        dim = D if horizontal else D - 1
        size = table.sizes[dim]

        def ends_after(h):
            return (h + self.R - 1) // self.R * product - h * rate > target

        if D == 1:

            def test(pos):
                i, j = (index, pos) if horizontal else (pos, index)
                return ends_after(sum(table.prefixes(i, j)))

            first, last = 1, size + 1
            while first < last:
                mid = (first + last) // 2
                if test(mid):
                    last = mid
                else:
                    first = mid + 1
            return first

        fixed = G.locate(D - 1, index, True) if horizontal else G.locate(D, index)
        bound = table.sizes[1] - 1 + (dim - 1) * (table.q - 1)

        def grade_at(pos):
            return pos if horizontal else bound - pos

        def test(grade, local):
            (r, i), (k, j) = (
                (fixed, (grade, local)) if horizontal else ((grade, local), fixed)
            )
            if k < r:
                return False
            if k - r >= table.q:
                return True
            return ends_after(sum(table._prefix(r, i, k, j)))

        lo, hi = 0, bound + 1
        while lo < hi:
            mid = (lo + hi) // 2
            grade = grade_at(mid)
            n = G.at(dim, grade)
            assert n > 0
            if test(grade, n):
                hi = mid
            else:
                lo = mid + 1
        if lo > bound:
            return size + 1
        grade = grade_at(lo)
        first, last = 1, G.at(dim, grade)
        while first < last:
            mid = (first + last) // 2
            if test(grade, mid):
                last = mid
            else:
                first = mid + 1
        start = (
            G.through(dim, grade - 1) if horizontal else size - G.through(dim, grade)
        )
        return start + first

    def tile(self, index):
        """One-based tile number to (x,y,width,height) on the original pallet."""
        if not 1 <= index <= self.n:
            raise IndexError(index)
        pos = index - 1
        if pos < self.R * self.mcount:
            i, pos = divmod(pos, self.mcount)
            i += 1
            m0 = self.M // self.a
            j = self._first_crossing("M", i, pos // m0 * self.b) - 1
            X, _, P, _ = self.crossing(i, j)
            pos -= (X - self.d * P) // self.b * m0
            active = "M"
        else:
            j, pos = divmod(pos - self.R * self.mcount, self.ccount)
            j += 1
            n0 = self.C // self.b
            i = self._first_crossing("C", j, pos // n0 * self.a) - 1
            _, Y, _, Q = self.crossing(i, j)
            pos -= (Y + self.d * Q) // self.a * n0
            active = "C"
        x, y, nx, ny, w, h = self.grid(active, i, j)
        assert 0 <= pos < nx * ny
        x += pos % nx * w
        y += pos // nx * h
        if self.transpose:
            x, y, w, h = y, x, h, w
        return tuple(self.scale * c for c in (x, y, w, h))


def increment_test(R, m0, n0, e, b):
    """A Farey-neighbor test ensuring nonnegative column deviations."""
    g = gcd(m0, n0)
    mu, nu = m0 // g, n0 // g
    tau = R * m0 - (pow(nu, -1, mu) if mu > 1 else 0)
    return e * tau < b * g


def decide(A, B, a0, b0, n):
    """Return an indexed witness, False for a proved obstruction, or None.

    None covers every instance outside the recognized hypotheses and
    those failing sufficiency without meeting a rejection condition.
    """
    if any(type(x) is not int or x <= 0 for x in (A, B, a0, b0, n)):
        raise ValueError("five positive integers required")
    g = gcd(a0, b0)
    a0, b0 = a0 // g, b0 // g
    if min(a0, b0) < 2:
        return None
    W0, H0 = A // g, B // g
    p = a0 * b0
    loss = W0 * H0 - n * p
    if not loss > 0 or min(W0, H0) < max(a0, b0):
        return None
    for flip in (False, True):
        W, H = (H0, W0) if flip else (W0, H0)
        for a, b in ((a0, b0), (b0, a0)):
            r, s, u, v = (-W) % a, (-H) % a, W % b, H % b
            if min(r, s, u, v) == 0 or r + s > a or u + v > b:
                continue
            d = gcd(r, u)
            R, T = r // d, u // d
            if not 2 <= R < T:
                continue
            e = v // R
            if e * R != v or e * T != s or d * e * R * T != loss:
                continue
            m0 = (H * pow(a, -1, b) % b) // R
            n0 = (H * pow(b, -1, a) % a) // T
            M, C = a * m0, b * n0
            if (
                min(m0, n0) == 0
                or M - C != e
                or R * M + T * C != H
                or max(R * M, T * C) >= p
            ):
                continue
            Z = a * (-pow(a, -1, b) % b)
            q = (T + R - 1) // R
            z = q * R - T
            if r * (Z + 1) >= p or p < (R + z) * d * Z:
                continue
            if W != (q + 1) * p - (R + T) * d * Z - r:
                continue
            if R * R - T * z <= 1:
                return Packing(W, H, a, b, d, e, m0, n0, Z, R, T, g, flip)
            c = q * z - R
            if q == 2 or c < 0 or (0 < c and q * c < z):
                return False
            if increment_test(R, m0, n0, e, b):
                return False
    return None
