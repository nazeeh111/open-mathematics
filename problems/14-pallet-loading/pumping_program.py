"""Indexed positive-path transitions for the inverse-distance theorem in uniform-walls.tex.

Uses only the Python standard library and the public problem's large, cyclic
and paired modules. Use finite() and panel_replay only for short checks.
"""
from dataclasses import dataclass
from math import gcd, isqrt

from cyclic import Array, verify_array
from large import Plan, Step, x, y
from paired import _List
from pumping import inverse, rounded, MATCHES, PANEL
from equal_area import Rows, interval, area, require


def vacancy_list(W, H, b, m, k):
    w, h = W % m, H % m
    prefix = ()
    if w + h > m:
        w, h = m - w, m - h
        prefix = y(-h) + x(-w)
    extras, rem = divmod(k - w * h, m)
    require(extras >= 0 and rem == 0, "vacancy congruence")
    q, z = divmod(extras, b // m)
    zones = [(w, h)]
    while q:
        height = min(q, b)
        zones.append((m * (b // m), height))
        q -= height
    if z:
        zones.append((m * z, 1))
    require(len(zones) <= 5, "initial list size")
    return tuple(zones), prefix


def _runs(rects, D):
    for w, h in rects:
        if w >= D and h:
            yield (w // D, h)


def _columns(source, D, start, size=0):
    """Open the direct column at start or return its entire residual list."""
    owner = _List(*source)
    for p in owner.original:
        n = min(start, p.w // D * p.h)
        start -= n
        c, r = divmod(n, p.h)
        body, done = owner.right(p, c * D)
        if done is not None:
            owner.pop(done)
        if r or (size and body is not None and body.w >= D):
            _, active = owner.right(body, D)
            active, completed = owner.top(active, r)
            if completed is not None:
                owner.pop(completed)
            return owner, owner.top(active, size)[1] if size else None
    require(not start and not size, "outside columns")
    return owner, None


@dataclass(frozen=True)
class Region:
    part: object
    nx: int
    ny: int

    @property
    def run(self):
        count = self.nx * self.ny
        return count, area(self.part) // count

    def open(self, owner, consumed):
        p = self.part
        w, h = p.w // self.nx, p.h // self.ny
        columns, rest = divmod(consumed, w * p.h)
        rows, rest = divmod(rest, w * h)
        p, old = owner.right(p, columns * w)
        if old is not None:
            owner.pop(old)
        p = owner.right(p, w)[1]
        p, old = owner.top(p, rows * h)
        if old is not None:
            owner.pop(old)
        p = owner.top(p, h)[1]
        reader = Rows(owner, p)
        for piece in reader.pieces(rest):
            owner.pop(piece)
        return reader


def _regions(owner, D):
    """Four possible regions per original residual rectangle."""
    for p in tuple(owner.items):
        nx, ny = p.w // D, p.h // D
        side, body = owner.right(p, nx * D)
        for strip, across in ((body, nx), (side, 1)):
            if strip is None:
                continue
            end, full = owner.top(strip, ny * D)
            if full is not None:
                yield Region(full, across, ny)
            if end is not None:
                yield Region(end, across, 1)


def _packet(owner, D, consumed):
    for region in tuple(_regions(owner, D)):
        if consumed < area(region.part):
            return region.open(owner, consumed)
        owner.pop(region.part)
        consumed -= area(region.part)
    raise IndexError("packet rank")


def _progressions(runs):
    last = 0
    for count, step in runs:
        yield (last + step, last + step * count, step)
        last += step * count


def _intersections(A, B):
    for a, x0, h in A:
        for b, x1, k in B:
            lo, hi = max(a, b), min(x0, x1)
            g = gcd(h, k)
            if lo > hi or (b - a) % g:
                continue
            stride = (k // g) * h
            first = a + h * ((b - a) // g * pow(h // g, -1, k // g))
            val = lo + (first - lo) % stride
            if val <= hi:
                yield val, hi, stride


def _rank(parts, stop):
    return sum((min(stop, last) - first) // stride + 1
               for first, last, stride in parts if stop >= first)


class Cuts:
    """Rank and select in two disjoint unions of progressions, clipped to a common end."""
    def __init__(self, runs):
        a, b = (tuple(_progressions(data)) for data in runs)
        self.stop = min(data[-1][1] if data else 0 for data in (a, b))
        self.all = a + b
        self.shared = tuple(_intersections(a, b))
        self.count = self.rank(self.stop)

    def rank(self, cut):
        return _rank(self.all, cut) - _rank(self.shared, cut)

    def select(self, i):
        if not 0 <= i <= self.count:
            raise IndexError(i)
        lo, hi = 0, self.stop
        while lo < hi:
            mid = (lo + hi) // 2
            if self.rank(mid) >= i:
                hi = mid
            else:
                lo = mid + 1
        return lo


@dataclass(frozen=True)
class Local:
    """A constant array certificate. The recursive expansion is used only for replay."""
    array: Array

    @property
    def residues(self):
        return self.array.width, self.array.height

    def transpose(self):
        a = self.array
        return Local(Array(a.T, a.R, a.M, a.C, a.N, a.D))

    def draw(self, out, X, Y):
        a = self.array
        require(a.R + a.T < 5000, "large cyclic patch, use the indexed array")
        p = out.plan.a * out.plan.b
        w, h = self.residues
        out.rectangle(X, Y, p + w, p)
        out.rectangle(X + p + w, Y, p, p + h)
        out.rectangle(X + p, Y + p + h, p + w, p)
        out.rectangle(X, Y + p, p, p + h)

        def dims(r, t):
            return r * a.D + t * a.N, r * a.M + t * a.C

        todo = [(X + p, Y + p, a.R, a.T)]
        while todo:
            ox, oy, r, t = todo.pop()
            w, h = dims(r, t)
            if not r or not t:
                out.rectangle(ox, oy, w, h)
                continue
            if r >= t:
                child = ((r - t) // 2, t)
                last = (r - t - child[0], t)
            else:
                child = (r, (t - r) // 2)
                last = (r, t - r - child[1])
            u, v = dims(*child)
            m, n = dims(*last)
            todo.append((ox, oy, *child))
            todo.append((ox + w - m, oy + h - n, *last))
            out.rectangle(ox, oy + v, w - m, h - v)
            out.rectangle(ox + u, oy, w - u, h - n)
            dx, dy = min(u, w - m), min(v, h - n)
            dw, dh = abs(w - m - u), abs(h - n - v)
            bottom = out.plan.H - oy - dy - dh if out.turned else oy + dy
            out.holes.append((ox + dx, bottom, dw, dh))


@dataclass(frozen=True)
class ArrayStep(Step):
    local: Local

    def reflect(self, transpose=False):
        s = super().reflect(transpose)
        return ArrayStep(s.before, s.after, s.g, s.c, s.d,
                         self.local.transpose() if transpose else self.local)


def local_array(a, b, N, first, second):
    d, e = gcd(first.w, second.w), gcd(first.h, second.h)
    z = Array(first.w // d, second.w // d, d * N, d * (N - 1), e * N, e * (N - 1))
    require(z.waste == area(first) == area(second), "local loss")
    require(max(z.width, z.height) < a * b, "local dimensions")
    require(verify_array(z.width, z.height, a, b, z.area_covered // (a * b), z),
            "bad array certificate")
    return Local(z)


class Program(Plan):
    state_limit = 10000
    conjugator_limit = 20001
    packet = 10**12

    def __init__(self, W, H, a, b):
        if not all(type(z) is int and z > 0 for z in (W, H, a, b)) or W < H:
            raise ValueError("normalized landscape board required")
        self.W, self.H, self.a, self.b = W, H, a, b
        self.J, self.N, self.D = inverse(a, b)
        self.k = rounded(W, H, a, b)
        self.first, self.last = x(W) + y(H), y(H) + x(W)
        self.sources = tuple(vacancy_list(W, H, b, m, self.k) for m in (a, b))
        self.full = Cuts(_runs(boxes, self.D) for boxes, _ in self.sources)
        data = []
        for source in self.sources:
            owner = _columns(source, self.D, self.full.stop)[0]
            data.append([r.run for r in _regions(owner, self.D)])
        self.end = Cuts(data)
        require(self.full.stop * self.D + self.end.stop == self.k, "missing area")
        self.count = max(1, self.full.count + MATCHES * self.end.count)
        require(self.count <= 180000 * self.J, "transition count")
        self.peak = self.depth = 0

    @property
    def panels(self):
        base = PANEL * self.a * self.b
        L = min(isqrt(self.count - 1) + 1, self.H // base)
        if not L or self.W * self.H < base * base * self.count:
            raise ValueError("insufficient room")
        return L, ((self.count - 1) // (L * L) + 1) | 1

    def group(self, j):
        """Return a direct action or the nonidle prefix of one residual overlap."""
        if type(j) is not int or not 0 <= j < max(1, self.full.count + self.end.count):
            raise IndexError(j)
        if not self.k:
            return ((Step(self.first, self.last, (), 0, 0), None),)
        direct = j < self.full.count
        if direct:
            lo, hi = self.full.select(j), self.full.select(j + 1)
            (left, u), (right, v) = (_columns(source, self.D, lo, hi - lo)
                                      for source in self.sources)
            entries = [(u, v)]
        else:
            i = j - self.full.count
            lo, hi = self.end.select(i), self.end.select(i + 1)
            left, right = (_columns(source, self.D, self.full.stop)[0]
                           for source in self.sources)
            a, b = (_packet(owner, self.D, lo) for owner in (left, right))
            entries = interval(a, b, hi - lo)

        def state():
            return self._lift(left.global_word(), right.global_word()) + self.last

        U = self.first if j == 0 else state()
        steps = []
        for u, v in entries:
            require(area(u) == area(v) > 0, "bad piece pair")
            P, Q = left.pop(u), right.pop(v)
            V = state()
            if direct:
                require((u.w, u.h) == (v.w, v.h), "direct shape")
                t = Step(U, V, self._lift(P, Q), u.w, u.h)
            else:
                if self.N % self.a == 0:
                    P += x(u.w) + y(u.h)
                    first, second = u, v
                else:
                    Q += x(v.w) + y(v.h)
                    first, second = v, u
                patch = local_array(self.a, self.b, self.N, first, second)
                t = ArrayStep(U, V, self._lift(P, Q), *patch.residues, patch)
            require(t.valid(self.a, self.b, self.state_limit, 10000), "invalid step")
            steps.append((t, (u, v)))
            U = V
        self.peak = max(self.peak, left.maximum, right.maximum)
        self.depth = max(self.depth, left.depth, right.depth)
        require(self.peak <= 100 and self.depth <= 16, "prefix or list length")
        require(1 <= len(steps) <= (1 if direct else MATCHES), "group size")
        if j + 1 == self.full.count + self.end.count:
            require(U == self.last, "unfinished program")
        return tuple(steps)

    def step(self, index, turned=False):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        if index < self.full.count:
            j, n = index, 0
        else:
            g, n = divmod(index - self.full.count, MATCHES)
            j = self.full.count + g
        entries = self.group(j)
        if n < len(entries):
            t = entries[n][0]
        else:
            state = entries[-1][0].after
            t = Step(state, state, (), 0, 0)
        return t.reflect() if turned else t

    def all_groups(self, limit=2000):
        groups = max(1, self.full.count + self.end.count)
        if groups > limit:
            raise ValueError("use indexed access for a long schedule")
        for j in range(groups):
            yield from self.group(j)

    def finite(self, limit=100):
        steps = []
        for t, _ in self.all_groups(limit):
            steps.append(t)
            if len(steps) > limit:
                raise ValueError("finite replay too large")
        return Finite(self, steps)


class Finite(Program):
    """Small replay fixture dropping identity padding and caching all transitions."""
    def __init__(self, program, steps):
        self.__dict__.update(vars(program))
        self.steps = tuple(steps)
        self.count = len(self.steps)

    def step(self, index, turned=False):
        t = self.steps[index]
        return t.reflect() if turned else t
