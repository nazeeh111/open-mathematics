"""A binary reader for one-spare channels between rectangular holes.

The verification path works on multiplicities, ranks and endpoint implications.
No geometric dimension is used as an unguarded iteration count. Coordinates
are normalized. The short side of a tile is z.a, the long side z.b.
"""

from collections import defaultdict
from itertools import pairwise, product
from math import gcd
from typing import NamedTuple

import movable_strands as ms
from criterion import Checks
from movable_strands import Spec
from waste_kernel import Instance


def _need(test, why="inconsistent hole record"):
    if not test:
        raise ValueError(why)


class _Fillings:
    """All fillings in increasing A count, accessed by rank in binary."""

    def __init__(self, z, h):
        _need(0 <= h <= z.H)
        self.z, self.h = z, h
        self.lo = h * pow(z.a, -1, z.b) % z.b
        self.count = 1 + (h - z.a * self.lo) // (z.a * z.b)
        self.fee = max(0, self.count - 2)

    def at(self, i):
        _need(0 <= i < self.count)
        a, b = self.z.a, self.z.b
        u = self.lo + i * b
        return u, (self.h - u * a) // b

    def index(self, counts):
        i = (counts[0] - self.lo) // self.z.b
        _need(counts == self.at(i))
        return i


def _params(z, specs, budget):
    ms._input(z, specs)
    p = z.a * z.b
    _need(2 <= z.a < z.b)
    if budget is None:
        if z.H < 2 * p:
            budget = 0
        elif _Fillings(z, z.H).count <= 2:
            budget = min(
                z.W, sum(s.width for s in specs if not _Fillings(z, s.height).count)
            )
        else:
            budget = z.W * (z.H // p)
    _need(type(budget) is int and budget >= 0)
    return budget, 1 + len(specs) + budget


def bit_limit(z, specs, budget=None, *, ordered=False):
    """An upper bound on the number of supplied bits."""
    _, d = _params(z, specs, budget)
    extra = sum(s.x is None for s in specs) * (min(z.a, z.W + 1) - 1).bit_length()
    return 1 + 2000 * d * (100000 * d).bit_length() + (extra if ordered else 0)


def _transpose(z, specs):
    return (
        Instance(z.H, z.W, z.a, z.b, z.n),
        tuple(Spec(t.height, t.width, t.y, t.x) for t in specs),
    )


class Summary(NamedTuple):
    holes: tuple
    groups: int
    ordinary: int
    ports: int
    comparisons: int
    implications: int
    exposure: int


class _Fields:
    def __init__(self, d, bits):
        self.k = (100000 * d).bit_length()
        self.maxfields = 2000 * d
        self.pos = 0
        self.writing = bits is None
        if self.writing:
            self.data = []
        else:
            k = self.k
            _need(type(bits) is str and 0 < len(bits) <= k * self.maxfields)
            _need(len(bits) % k == 0 and all(c in "01" for c in bits))
            self.data = [int(bits[i : i + k], 2) for i in range(0, len(bits), k)]

    def take(self, old=None):
        if self.writing:
            _need(type(old) is int and 0 <= old < 1 << self.k)
            self.data.append(old)
        _need(self.pos < len(self.data) <= self.maxfields)
        self.pos += 1
        return self.data[self.pos - 1]

    def size(self, old=None):
        n = self.take(old)
        if not self.writing:
            _need(n <= len(self.data) - self.pos, "truncated list")
        return n

    def vector(self, n, old=None):
        return tuple(self.take(old[i] if self.writing else None) for i in range(n))

    def finish(self):
        _need(self.pos == len(self.data), "trailing fields")
        if self.writing:
            return "".join(format(x, f"0{self.k}b") for x in self.data)


def _reference(z, coords, x):
    """Choose any retained labels with the two indices of x."""
    i = next(k for k, y in enumerate(coords) if (y - x) % z.b == 0)
    j = next(k for k, y in enumerate(coords) if (y - x) % z.a == 0)
    return i, j


def _free(z, holes, x):
    active = sorted((y, y + h) for X, y, w, h in holes if X <= x < X + w)
    prev, free = 0, []
    for lo, hi in active + [(z.H, z.H)]:
        _need(lo >= prev, "overlapping holes")
        if lo > prev:
            free.append((prev, lo))
        prev = hi
    return tuple(free)


def _sweep(z, holes):
    """Close only the channels between continuing holes that see a changed marker."""
    xs = sorted({v for x, y, w, h in holes for v in (x, x + w)} | {0, z.W})
    active = {r: 0 for r in _free(z, holes, 0)}
    for x in xs[1:-1]:
        fresh = _free(z, holes, x)
        changes = [(Y, Y + h) for X, Y, w, h in holes if x in (X, X + w)]
        walls = sorted((Y, Y + h) for X, Y, w, h in holes if X < x < X + w)
        bottom = 0
        for top, end in walls + [(z.H, z.H)]:
            if any(bottom <= y < t <= top for y, t in changes):
                old = tuple(
                    (lo, hi, v)
                    for (lo, hi), v in sorted(active.items())
                    if bottom <= lo < hi <= top
                )
                new = tuple((lo, hi) for lo, hi in fresh if bottom <= lo < hi <= top)
                for lo, hi, v in old:
                    del active[lo, hi]
                active.update((p, x) for p in new)
                yield x, bottom, top, old, new
            bottom = end
        _need(sorted(active) == list(fresh))
    yield z.W, 0, z.H, tuple((lo, hi, v) for (lo, hi), v in sorted(active.items())), ()


def _ordered(z, specs, d, stream, residues, points=None):
    """Place I-coordinates while retaining the order and every short x gap.

    Each free x gives its residue modulo the smaller tile side a. In this
    routine J-coordinates and signed carry gaps have already been chosen.
    """
    a, b = z.a, z.b
    p = a * b
    n = 2 * len(specs) + 2
    inv, invb = pow(a, -1, b), pow(b, -1, a)
    old = None
    if points:
        vals = tuple(x * inv % b for x in points)
        old = ms._order(vals)
    ranks = stream.vector(n, old)
    order = stream.vector(n, ms._order(points) if points else None)
    _need(ranks == ms._order(ranks) and order == ms._order(order))
    J = [0, z.W * invb % a]
    for s, x in zip(specs, residues):
        J.extend((x * invb % a, (x + s.width) * invb % a))

    bounds = ms._Differences(n)
    for i in range(n):
        bounds.lower(0, i, 0)
        bounds.lower(i, 0, 1 - b)
    for i, x in ms._pins(z, specs):
        bounds.equal(0, i, x * inv % b)
    for i, j in pairwise(sorted(range(n), key=ranks.__getitem__)):
        if ranks[i] == ranks[j]:
            bounds.equal(i, j, 0)
        else:
            bounds.lower(i, j, 1)
    for k, s in enumerate(specs):
        i = 2 * k + 2
        delta = s.width * inv % b
        if ranks[i + 1] < ranks[i]:
            delta -= b
        bounds.equal(i, i + 1, delta)

    if points:
        carries = tuple((x - a * i - b * j) // p for x, i, j in zip(points, vals, J))
    for i, j in pairwise(sorted(range(n), key=order.__getitem__)):
        old = None
        if points:
            old = (
                min(d + 3, carries[j] - carries[i]) + 1,
                min(d + 1, points[j] - points[i]),
            )
        raw, gap = stream.vector(2, old)
        lift = raw - 1
        _need(lift <= d + 3 and gap <= d + 1 and (gap == 0) == (order[i] == order[j]))
        if lift == d + 3:
            _need(gap == d + 1)
            continue
        value = gap - p * lift - b * (J[j] - J[i])
        if gap <= d:
            q, r = divmod(value, a)
            _need(not r)
            bounds.equal(i, j, q)
        else:
            bounds.lower(i, j, -((-value) // a))
    return bounds.solve(), tuple(J)


def _prefix(z, specs, bits, source):
    """In the optional ordered mode, supply just x mod a for every free x."""
    if source:
        if source.oldx is None:
            return "0", None, None
    else:
        _need(type(bits) is str and bits and bits[0] in "01")
        if bits[0] == "0":
            return "", None, bits[1:]
    width = (min(z.a, z.W + 1) - 1).bit_length()
    residues = []
    prefix = ["1"]
    pos = 1
    for k, s in enumerate(specs):
        if s.x is not None:
            residues.append(s.x % z.a)
            continue
        if source:
            r = source.oldx[2 * k + 2] % z.a
            prefix.append(format(r, f"0{width}b"))
        else:
            chars = bits[pos : pos + width]
            _need(len(chars) == width and all(q in "01" for q in chars))
            r = int(chars, 2)
            _need(r < z.a)
            pos += width
        residues.append(r)
    return "".join(prefix), tuple(residues), None if source else bits[pos:]


class _Geometry:
    def __init__(self, z, specs, d, stream, src, residues):
        self.z, self.stream, self.src = z, stream, src
        self.p = z.a * z.b
        n = 2 * len(specs) + 2

        def indexes(axis, ss, orders):
            left = stream.vector(n, orders[0] if src else None)
            right = stream.vector(n, orders[1] if src else None)
            return (
                ms._indices(axis, ss, left, z.a, z.b),
                ms._indices(axis, ss, right, z.b, z.a),
            )

        if residues is None:
            xi, xj = indexes(z, specs, src.rx if src else None)
        else:
            xi, xj = _ordered(z, specs, d, stream, residues, src.oldx if src else None)
        self.yi, self.yj = indexes(*_transpose(z, specs), src.ry if src else None)
        cap = 1024 * d

        def times(axis, ss, ii, jj, total, points):
            order = stream.vector(total, ms._order(points) if src else None)
            _need(order == ms._order(order))
            old = (
                tuple(
                    min(cap, v // self.p - u // self.p)
                    for u, v in pairwise(sorted(set(points)))
                )
                if src
                else None
            )
            clips = stream.vector(max(order), old)
            recovered = ms._events(axis, ss, ii, jj, order, clips, cap)
            return points if src else recovered

        self.ys = ys = times(
            *_transpose(z, specs), self.yi, self.yj, n, src.ys if src else None
        )
        nx = stream.size(len(src.extra) if src else None)
        _need(nx <= 16 * d)
        xi, xj = list(xi), list(xj)
        for k in range(nx):
            ref = _reference(z, src.xs, src.extra[k]) if src else None
            i, j = stream.vector(2, ref)
            _need(max(i, j) < n)
            xi.append(xi[i])
            xj.append(xj[j])
        points = src.xs + src.extra if src else None
        xs = times(z, specs, xi, xj, n + nx, points)
        self.extra = xs[n:]
        self.used = set()
        _need(self.extra == tuple(sorted(set(self.extra))))
        # A transfer in one channel can align with a remote hole side.
        self.events = sorted(set(xs[:n]))
        _need(self.events[0] == 0 and self.events[-1] == z.W)
        holes = []
        for k, s in enumerate(specs):
            i = 2 + 2 * k
            x, y = xs[i], ys[i]
            _need(xs[i + 1] == x + s.width and ys[i + 1] == y + s.height)
            _need((s.x is None or s.x == x) and (s.y is None or s.y == y))
            holes.append((x, y, s.width, s.height))
        self.holes = tuple(holes)

    def ylevel(self, y=None):
        """An edit endpoint lies within a free channel of controlled height."""
        old = None
        if self.src:
            k = max(
                (i for i, w in enumerate(self.ys) if w <= y), key=self.ys.__getitem__
            )
            old = (
                *_reference(self.z, self.ys, y),
                k,
                y // self.p - self.ys[k] // self.p,
            )
        i, j, k, d = self.stream.vector(4, old)
        _need(max(i, j, k) < len(self.ys))
        q = self.ys[k] // self.p + d
        v = (self.z.a * self.yi[i] + self.z.b * self.yj[j]) % self.p + self.p * q
        _need(self.ys[k] <= v <= self.z.H)
        return v

    def control(self, x=None):
        i = self.stream.take(self.src.extra.index(x) if self.src else None)
        _need(i < len(self.extra))
        self.used.add(i)
        return self.extra[i]


def _length(seq):
    return sum(v - u for _, u, v in seq)


def _counts(face):
    return tuple(map(_length, face))


def _concat(parts):
    return tuple(tuple(item for part in parts for item in part[k]) for k in (0, 1))


def _pieces(lo, hi, edits):
    levels = sorted({lo, hi} | {v for e in edits for v in e if lo < v < hi})
    for x, y in pairwise(levels):
        yield x, y, any(i <= x < j for i, j in edits)


class _Implications:
    def __init__(self):
        self.edges = defaultdict(set)
        self.yes = set()
        self.no = set()

    def pin(self, label, value):
        (self.yes if value else self.no).add(label)

    def edge(self, x, y):
        self.edges[x].add(y)

    def same(self, x, y):
        self.edge(x, y)
        self.edge(y, x)

    def solve(self):
        work = list(self.yes)
        while work:
            x = work.pop()
            _need(x not in self.no, "incompatible orders")
            for y in self.edges.get(x, ()):
                if y not in self.yes:
                    self.yes.add(y)
                    work.append(y)
        return self.yes


class _Relations:
    """A token keeps a phase, a width and a set of marked split ranks."""

    def __init__(self, z):
        self.z = z
        self.width = z.b, z.a
        self.tokens = []
        self.faces = []
        self.bounds = []
        self.ordinary = []
        self.matches = []
        self.ports = []

    def born(self, counts, x):
        out = []
        for k, n in enumerate(counts):
            if n:
                j = len(self.tokens)
                self.tokens.append((k, x % self.width[k], {0, n}))
                out.append(((j, 0, n),))
            else:
                out.append(())
        return tuple(out)

    def phase(self, token):
        return self.tokens[token][1]

    def renew(self, token, x):
        return x % self.width[self.tokens[token][0]] == self.phase(token)

    def divide(self, lists, counts):
        prefix, suffix = [], []
        for seq, n in zip(lists, counts):
            _need(0 <= n <= _length(seq))
            left, right = [], []
            for tok, lo, hi in seq:
                cut = min(hi, lo + n)
                if lo < cut:
                    left.append((tok, lo, cut))
                if cut < hi:
                    right.append((tok, cut, hi))
                self.tokens[tok][2].add(cut)
                n -= cut - lo
            prefix.append(tuple(left))
            suffix.append(tuple(right))
        return tuple(prefix), tuple(suffix)

    def face(self, lists, height):
        u, v = _counts(lists)
        _need(u * self.z.a + v * self.z.b == height)
        self.faces.append(lists)
        return len(self.faces) - 1

    def pins(self, index, parts):
        for j in range(1, len(parts)):
            self.bounds.append((index, _concat(parts[:j])))

    def straight(self, entry, X, Y, low, high):
        _need(X < Y)
        last = self.face(self.faces[entry], high - low)
        self.ordinary.append((entry, last, X, Y, low, high))
        return last

    def match(self, i, j, x, piece):
        self.matches.append((i, j, x, piece))

    def _expand(self, lists):
        def fragments(seq):
            for tok, l, r in seq:
                for cut in sorted(self.tokens[tok][2]):
                    if l <= cut < r:
                        yield tok, cut

        return tuple(tuple(fragments(seq)) for seq in lists)

    def _terminal(self, formula, left, right, L, R):
        """All endpoint implications of a conservative time interval."""
        A, B = self.atomic[left]
        _need(self.atomic[right] == (A, B))
        a, b = self.z.a, self.z.b
        P = a * b
        inverse = pow(b, -1, a)
        clocks = {}
        for i, j in product(range(len(A)), range(len(B))):
            p, q = self.phase(A[i][0]), self.phase(B[j][0])
            clocks[i, j] = p + b * ((q - p) * inverse % a)
        for si, sj in clocks:
            for backwards in (False, True):
                src, dst = (right, left) if backwards else (left, right)
                start, end = (R - 1, L) if backwards else (L, R - 1)
                before = min if backwards else max
                after = max if backwards else min
                reach = {}
                for i in range(si, len(A)):
                    for j in range(sj, -1, -1):
                        d = before(
                            reach.get((i - 1, j), start), reach.get((i, j + 1), start)
                        )
                        c = clocks[i, j]
                        if backwards:
                            v = after(end, d - (d - c) % P)
                        else:
                            v = after(end, d + (c - d - 1) % P)
                        reach[i, j] = v
                        if v == end:
                            formula.edge((src, A[si], B[sj]), (dst, A[i], B[j]))

    def _aperture(self, formula, port):
        left, right, core, pre, post, L, R, _low, _high = port
        A, B = self._expand(core)
        X, Y = (
            tuple(len(s) for s in self._expand(pre)),
            tuple(len(s) for s in self._expand(post)),
        )
        a, b = self.z.a, self.z.b
        pa = tuple((self.phase(t) - L) % b for t, _ in A)
        pb = tuple((self.phase(t) - L) % a for t, _ in B)
        C = Checks(a, b, pa, pb, X, Y, R - L)
        _need(C.ok, "insufficient time to move the opening")
        for side, i, j, value in C.unary:
            formula.pin(((left, right)[side], A[i], B[j]), value)
        for i, j, k, l, value in C.pairs:
            src, dst = (left, A[i], B[j]), (right, A[k], B[l])
            if value:
                formula.edge(src, dst)
            else:
                formula.edge(dst, src)

    def solve(self, d):
        self.ngroups = sum(len(s) - 1 for _, _, s in self.tokens)
        _need(self.ngroups <= 256 * d)
        self.atomic = [self._expand(f) for f in self.faces]
        F = _Implications()
        for side, (A, B) in enumerate(self.atomic):
            for i, j in product(range(len(A)), range(len(B))):
                if i + 1 < len(A):
                    F.edge((side, A[i], B[j]), (side, A[i + 1], B[j]))
                if j:
                    F.edge((side, A[i], B[j]), (side, A[i], B[j - 1]))
        for side, prefix in self.bounds:
            a, b = self._expand(prefix)
            A, B = self.atomic[side]
            _need(a == A[: len(a)] and b == B[: len(b)])
            for i, j in product(a, B[len(b) :]):
                F.pin((side, i, j), False)
            for i, j in product(A[len(a) :], b):
                F.pin((side, i, j), True)
        for old, new, x, part in self.matches:
            A, B = self._expand(part)
            for i, j in product(A, B):
                if not self.renew(i[0], x) or not self.renew(j[0], x):
                    F.same((old, i, j), (new, i, j))
        for i, j, L, R, _, _ in self.ordinary:
            self._terminal(F, i, j, L, R)
        for port in self.ports:
            self._aperture(F, port)
        self.truth = F.solve()
        self.ncomparisons = sum(len(a) * len(b) for a, b in self.atomic)
        self.nimplications = sum(map(len, F.edges.values()))


def _minus(x, y):
    return x[0] - y[0], x[1] - y[1]


class _Machine:
    def __init__(self, geo):
        self.g = geo
        self.z = geo.z
        self.p = geo.p
        self.rel = _Relations(geo.z)
        self.nums = geo.stream
        self.src = geo.src
        self.edits = 0
        self.charge = 0

    def choose(self, x, lo, hi):
        choices = _Fillings(self.z, hi - lo)
        _need(choices.count, "unfillable vertical prefix")
        if choices.count == 1:
            return choices.at(0)
        old = choices.index(self.src.counts(x, lo, hi)) if self.src else None
        return choices.at(self.nums.take(old))

    def _bands(self, x, y0, y1):
        old = self.src.bands(x, y0, y1) if self.src else None
        n = self.nums.size(len(old) if self.src else None)
        self.edits += n
        bands = []
        prior = y0
        for k in range(n):
            lo, hi = old[k] if self.src else (None, None)
            start = self.g.ylevel(lo)
            end = self.g.ylevel(hi)
            _need(prior <= start < end <= y1)
            bands.append((start, end))
            prior = end
        return bands

    def interface(self, x, old, free, y0, y1):
        """Old and new faces meet at x. Unedited pieces agree in order per type."""
        R = self.rel
        bands = self._bands(x, y0, y1)
        for l, y, w, h in self.g.holes:
            if y + h <= y0 or y >= y1:
                continue
            if x == l or x == l + w:
                _need(any(lo <= y and y + h <= hi for lo, hi in bands))
            elif l < x < l + w:
                _need(all(hi <= y or lo >= y + h for lo, hi in bands))
        flow = {}
        for (lo, hi), face in old.items():
            parts = []
            seen = 0, 0
            remaining = R.faces[face]
            for l, r, edited in _pieces(lo, hi, bands):
                if r == hi:
                    piece = remaining
                else:
                    upto = self.choose(x - 1, lo, r)
                    piece, remaining = R.divide(remaining, _minus(upto, seen))
                    seen = upto
                parts.append(piece)
                if edited:
                    _need(all(R.renew(tok, x) for seq in piece for tok, _, _ in seq))
                else:
                    flow[l, r] = face, piece
            R.pins(face, parts)
        result = {}
        for lo, hi in free:
            parts = []
            links = []
            for l, r, edited in _pieces(lo, hi, bands):
                if edited:
                    piece = R.born(self.choose(x, l, r), x)
                else:
                    _need((l, r) in flow, "unmatched piece")
                    source, piece = flow.pop((l, r))
                    links.append((source, piece))
                parts.append(piece)
            f = R.face(_concat(parts), hi - lo)
            R.pins(f, parts)
            for source, piece in links:
                R.match(source, f, x, piece)
            result[lo, hi] = f
        _need(not flow)
        return result

    def _opening(self, old, low, high, core_counts):
        oldx, oldy = old if self.src else (None, None)
        x = self.g.control(oldx)
        y = self.g.ylevel(oldy)
        _need(low <= y <= high - self.p)
        u, v = core_counts
        ranks = _Fillings(self.z, y - low).at(0)
        _need(ranks[0] <= u and ranks[1] <= v)
        return x, ranks

    def central(self, lo, hi, x, y, entry, cuts):
        R = self.rel
        a, b = self.z.a, self.z.b
        choices = _Fillings(self.z, hi - lo)
        c0, c1 = choices.at(0), choices.at(1)
        _need(c0[0] + b == c1[0] and c0[1] == c1[1] + a)
        counts = c0[0], c1[1]
        trace = self.src
        if trace:
            first, last = cuts[0], cuts[-1]
            old = tuple((t, trace.bands(t, lo, hi)[0][0]) for t in (first, last))
        else:
            old = None, None
        L, p = self._opening(old[0], lo, hi, counts)
        U, q = self._opening(old[1], lo, hi, counts)
        _need(x < L <= U < y)
        source = R.straight(entry, x, L, lo, hi)
        original = R.faces[source]
        excess = _minus(_counts(original), counts)
        _need(excess in ((b, 0), (0, a)))
        pre, tail = R.divide(original, p)
        block, post = R.divide(tail, excess)
        _need(all(R.renew(tok, L) for seq in block for tok, _, _ in seq))
        left = R.face(original, hi - lo)
        R.pins(left, (pre, block, post))
        R.match(source, left, L, original)
        core = _concat((pre, post))
        _need(_counts(core) == counts)
        first, last = R.divide(core, q)
        outgoing = self.choose(U, lo, hi)
        extra = _minus(outgoing, counts)
        _need(extra in ((b, 0), (0, a)))
        block = R.born(extra, U)
        out = _concat((first, block, last))
        right = R.face(out, hi - lo)
        R.pins(right, (first, block, last))
        R.ports.append((left, right, core, pre, first, L, U, lo, hi))
        target = R.face(out, hi - lo)
        R.match(right, target, U, out)
        return R.straight(target, U, y, lo, hi)

    def channel(self, lo, hi, x, y, entry):
        R = self.rel
        h = hi - lo
        options = _Fillings(self.z, h)
        options.index(_counts(R.faces[entry]))
        if options.count == 1:
            return R.straight(entry, x, y, lo, hi)
        cuts = self.src.transfers(x, y, lo, hi) if self.src else None
        if options.count == 2:
            flag = self.nums.take(int(bool(cuts)) if self.src else None)
            _need(flag in (0, 1))
            if not flag:
                return R.straight(entry, x, y, lo, hi)
            return self.central(lo, hi, x, y, entry, cuts)
        n = self.nums.size(len(cuts) if self.src else None)
        for k in range(n):
            v = self.g.control(cuts[k] if self.src else None)
            _need(x < v < y)
            f = R.straight(entry, x, v, lo, hi)
            edits = self.edits
            entry = self.interface(v, {(lo, hi): f}, [(lo, hi)], lo, hi)[lo, hi]
            _need(self.edits > edits)
            x = v
        return R.straight(entry, x, y, lo, hi)

    def run(self, budget, d):
        R = self.rel
        free = _free(self.z, self.g.holes, 0)
        active = {
            (lo, hi): R.face(R.born(self.choose(0, lo, hi), 0), hi - lo)
            for lo, hi in free
        }
        for y, bottom, top, old, new in _sweep(self.z, self.g.holes):
            ending = {}
            for lo, hi, x in old:
                self.charge += (y - x) * _Fillings(self.z, hi - lo).fee
                _need(self.charge <= budget, "exposure budget")
                ending[lo, hi] = self.channel(lo, hi, x, y, active.pop((lo, hi)))
            if y < self.z.W:
                active.update(self.interface(y, ending, new, bottom, top))
            else:
                _need(not active)
                active = ending
        for face in active.values():
            _need(all(R.renew(t, self.z.W) for seq in R.faces[face] for t, _, _ in seq))
        _need(len(self.g.used) == len(self.g.extra))
        _need(self.edits <= 16 * d and len(R.ports) <= 6 * d)
        word = self.nums.finish()
        R.solve(d)
        return word, Summary(
            self.g.holes,
            R.ngroups,
            len(R.ordinary),
            len(R.ports),
            R.ncomparisons,
            R.nimplications,
            self.charge,
        )


def _process(z, specs, bits, budget=None, source=None):
    budget, d = _params(z, specs, budget)
    prefix, residues, body = _prefix(z, specs, bits, source)
    stream = _Fields(d, body)
    geo = _Geometry(z, specs, d, stream, source, residues)
    machine = _Machine(geo)
    word, result = machine.run(budget, d)
    return prefix + word if source else None, result, machine


def read(z, specs, bits, *, budget=None):
    """Read a binary record, returning a summary or None on rejection."""
    try:
        return _process(z, specs, bits, budget)[1]
    except (TypeError, ValueError):
        return None


def verify(z, specs, bits, *, budget=None):
    """An accepted record certifies existence, including the exposure budget."""
    return read(z, specs, bits, budget=budget) is not None


def verify_pallet(A, B, u, v, n, bits):
    """Test the original five integers with unit vacancies, one label per cell."""
    if (
        any(type(k) is not int or k <= 0 for k in (A, B, u, v, n))
        or type(bits) is not str
    ):
        return False
    g = gcd(u, v)
    W, H = sorted((A // g, B // g), reverse=True)
    a, b = sorted((u // g, v // g))
    z = Instance(W, H, a, b, n)
    if not (0 <= z.waste <= len(bits) and 2 <= a < b):
        return False
    return verify(z, [Spec(1, 1)] * z.waste, bits)
