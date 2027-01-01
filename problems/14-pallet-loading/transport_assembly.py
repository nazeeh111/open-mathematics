"""Read a bounded-area pallet certificate by normal coordinates and 2-SAT.

Public inputs A, B, u, v, n are positive Python ints. The encoder takes
kernel grids in the axis order returned by waste_kernel.reduce_pallet.
The decoder returns grids in original units on geometric acceptance,
an empty tuple on arithmetic acceptance, and None on rejection.
See the companion guide for the short-height and long-board branches.
"""

from bisect import bisect_left
from collections import Counter
from itertools import pairwise, product
from math import gcd
from typing import NamedTuple

import marked_lines as ml
import stair_reader
import waste_kernel as wk
from cell_solver import Cell, Formula, need
from transport_queries import Transport, inverse
from transport_queries import reduce_word as join


def steps(path):
    for p, q in pairwise(path):
        if p != q:
            k = int(p[0] == q[0])
            need(p[1 - k] == q[1 - k], "not an axis step")
            yield k, q[k] - p[k]


def point(axis, t, pos):
    return (pos, t) if axis else (t, pos)


def perimeter(rect, p, q):
    """Any perimeter path from p to q, including both endpoints."""
    x, y, w, h = rect
    corners = [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]

    def side(z):
        a, b = z
        need(x <= a <= x + w and y <= b <= y + h)
        for i, on in enumerate((b == y, a == x + w, b == y + h, a == x)):
            if on:
                return i
        raise ValueError("not on the perimeter")

    i, j = side(p), side(q)
    return [p] + [corners[(i + t + 1) % 4] for t in range((j - i) % 4)] + [q]


class Reference(NamedTuple):
    path: list
    words: dict

    def extend(self, route):
        need(route[0] == self.path[-1])
        return Reference(
            self.path + route[1:],
            {d: join(d, g, steps(route)) for d, g in self.words.items()},
        )


def parameters(z):
    W, H, a, b, n = z
    need(all(type(v) is int and v > 0 for v in z))
    P = a * b
    k = W * H - n * P
    C = wk.LARGE_WALL
    need(
        W >= H >= P
        and 2 <= a < b <= 6 * k
        and gcd(a, b) == 1
        and H // P <= 3 * C * a
        and W * H <= 30 * C * C * k * P * P,
        "unsupported assembly dimensions",
    )
    return k, P


def graph_limits(z, k, d):
    W, H, a, b, _ = z
    N = 10 + W * H + W + H + a + b
    S = min(N, 2 + k + (H // (a * b)) * k // d)
    return 10000 * S * (128 * N).bit_length()


def limits_core(W, H, a, b, n):
    """Minimum and maximum data bits, excluding at most seven zero pad bits."""
    z = wk.Instance(W, H, a, b, n)
    k, P = parameters(z)
    q = H // P
    fields = 4096 * (k + (W * H + P * P - 1) // (P * P))
    if a <= 4:
        fields += k * (q + 1) * (a + 4)
    caps = [graph_limits(z, k, d) for d in (a, b)]
    return 2 * k * W.bit_length(), fields * W.bit_length() + sum(
        c + c.bit_length() for c in caps
    )


class Record(ml.Bits):
    def packet(self, cap, payload=""):
        """The length in bits precedes a normal-coordinate subword."""
        n = len(payload)
        need(n <= cap)
        length = 0
        for i in range(cap.bit_length() - 1, -1, -1):
            length = 2 * length + self.bit((n >> i) & 1)
        need(length <= cap)
        if self.write:
            for bit in payload:
                self.bit(int(bit))
            return payload
        need(self.i + length <= 8 * len(self.raw), "truncated graph")
        return "".join("1" if self.bit() else "0" for _ in range(length))


class Frame:
    """Only vacancy corners, exterior points and based loops need graph queries."""

    def __init__(self, z, tiles, holes, bits, stats):
        W, H, a, b, _ = z
        self.W, self.H, self.dims, self.holes = W, H, (a, b), holes
        self.refs = {}
        self.stats = stats
        words = {}
        if bits.write:
            actual, words = Transport.encode(W, H, a, b, tiles)
            need(set(actual) == holes, "vacancies changed")
        self.data = {}
        for d in self.dims:
            cap = graph_limits(z, len(holes), d)
            self.data[d] = bits.packet(cap, words.get(d, ""))
            stats["graph bits"] += len(self.data[d])
        self.reader = Transport(W, H, a, b, holes, self.data)
        stats["protected walks"] += len(holes)

    def anchor(self, p):
        if p not in self.refs:
            x, y = p
            if y == 0 or x in (0, self.W):
                path = [(0, 0), (x, 0), p]
            elif y == self.H:
                path = [(0, 0), (0, self.H), p]
            else:
                q = next(
                    (
                        (u, v)
                        for u, v in product((x - 1, x), (y - 1, y))
                        if (u, v) in self.holes
                    ),
                    None,
                )
                need(q is not None, "missing boundary contact")
                u, v = q
                path = [(0, 0), (u, 0), q, (x, v), p]
            self.refs[p] = Reference(path, self.reader.query(path))
        return self.refs[p]

    def bridge(self, left, right):
        """Use the line between the two endpoints to close a based loop."""
        self.stats["based loops"] += 1
        total = self.reader.query(left.path + right.path[::-1])
        return {
            d: join(d, inverse(left.words[d]), total[d], right.words[d])
            for d in self.dims
        }


def projection(path, axis, t, d, h, span):
    """Read start residues of the length-h contacts on one occupied interval."""
    shift = 0
    out = []
    inv = pow(h, -1, d)
    for kind, power in path:
        if kind == axis:
            shift = (shift + power) % d
        else:
            copies = power * inv % d
            need(h * (len(out) + copies) <= span, "projection length")
            out.extend([(t + shift) % d] * copies)
    need(shift == 0, "transverse drift")
    return out


def intervals(lo, hi, marks):
    for y in sorted(marks):
        need(lo <= y < hi)
        if lo < y:
            yield lo, y
        lo = y + 1
    if lo < hi:
        yield lo, hi


def spacing(D, coordinates, a, b):
    m = 2 * b + 1
    M = m * (a // 4)
    counts = Counter(v % m for v in coordinates)
    r = min(range(b - 1), key=lambda x: counts[x])
    start = m + r
    return tuple(range(start, D - m + 1, m)), tuple(range(start, D - m + 1, M))


def border(lines, x, lo, hi):
    i = bisect_left(lines, x)
    if i < len(lines) and lines[i] == x:
        return {x}
    return {s for s in lines[max(0, i - 1) : i + 1] if lo <= s < hi}


class Contact(NamedTuple):
    rect: tuple
    span: object
    i: int
    j: int

    def reference(self, p):
        rect = ml.turn(self.rect, self.span.axis)
        head = self.span.prefix_reference(self.i, self.j, rect[1])
        return head.extend(perimeter(self.rect, head.path[-1], p))


class Span:
    """One occupied interval and its two projected, ordered contact lists."""

    def __init__(self, owner, axis, t, lo, hi, left, right, shared):
        need(
            lo < hi
            and left.path[-1] == point(axis, t, lo)
            and right.path[-1] == point(axis, t, hi)
        )
        self.owner, self.axis, self.t = owner, axis, t
        self.lo, self.hi, self.left = lo, hi, left
        self.bits = owner.bits
        self.a, self.b = owner.dims
        self.dims = owner.dims
        self.id = len(owner.spans) if shared else None
        self.path = owner.frame.bridge(left, right)
        self.phases = []
        self.starts = ((), ())
        if self.bits.write:
            self.starts, target, _ = ml.scan(owner, owner.source, axis, t, (lo, hi))
        for k, h in enumerate(self.dims):
            d = self.dims[1 - k]
            reduced = projection(self.path[d], axis, t, d, h, hi - lo)
            raw = ml.restore(
                self.bits,
                reduced,
                d,
                (hi - lo) // h,
                (hi - lo) // owner.P,
                target[k] if self.bits.write else None,
            )
            owner.stats["restorations"] += (len(raw) - len(reduced)) // d
            self.phases.append(tuple(raw))
        m, n = map(len, self.phases)
        need(m * self.a + n * self.b == hi - lo, "segment height")
        self.counts = m, n
        self.fixed = {lo: (0, 0), hi: (m, n)}
        self.pinned = {}
        owner.stats["occupied spans"] += 1
        if shared:
            owner.spans.append(self)
            F = owner.F
            for i, j in product(range(m), range(n)):
                key = self.id, i, j
                F.keys.add(key)
                if i:
                    F.ban((key, 1), ((self.id, i - 1, j), 0))
                if j:
                    F.ban(((self.id, i, j - 1), 1), (key, 0))

    def level(self, i, j):
        return self.lo + i * self.a + j * self.b

    def prefix_reference(self, i, j, level):
        need(self.level(i, j) == level)
        words = {}
        for k, count in enumerate((i, j)):
            d = self.dims[1 - k]
            h = self.dims[k]
            route = []
            for phase in self.phases[k][:count]:
                offset = self.t - phase
                route.extend(
                    ((self.axis, -offset), (1 - self.axis, h), (self.axis, offset))
                )
            words[d] = join(d, self.left.words[d], route)
        return Reference(self.left.path + [point(self.axis, self.t, level)], words)

    def fix(self, i, j):
        """Pin a prefix in the shared comparison table."""
        m, n = self.counts
        need(0 <= i <= m and 0 <= j <= n, "invalid rank")
        if self.id is not None:
            if i and j < n:
                self.owner.F.ban(((self.id, i - 1, j), 0))
            if j and i < m:
                self.owner.F.ban(((self.id, i, j - 1), 1))

    def prefix(self, pos):
        ranks = tuple(
            self.bits.number(bisect_left(starts, pos)) for starts in self.starts
        )
        self.fix(*ranks)
        return ranks

    def boundary(self, pos):
        need(self.lo <= pos <= self.hi)
        if pos not in self.fixed:
            ranks = self.prefix(pos)
            need(self.level(*ranks) == pos, "wrong boundary")
            self.fixed[pos] = ranks
        return self.fixed[pos]

    def contact(self, i, j, k):
        w, h = self.dims[1 - k], self.dims[k]
        p = self.phases[k][j if k else i]
        rect = self.t - (self.t - p) % w, self.level(i, j), w, h
        need(rect[1] + h <= self.hi)
        return Contact(ml.turn(rect, self.axis), self, i, j)

    def pin(self, pos):
        """Record the tile covering a junction. A rank pair also pins its height."""
        if pos not in self.pinned:
            need(self.lo <= pos < self.hi)
            start, kind = 0, 0
            if self.bits.write:
                rect = self.owner.source[point(self.axis, self.t, pos)]
                _, start, _, h = ml.turn(rect, self.axis)
                kind = int(h == self.b)
            i, j = self.prefix(start)
            k = self.bits.bit(kind)
            self.fix(i + 1 - k, j + k)
            need(
                self.level(i, j) <= pos < self.level(i, j) + self.dims[k],
                "missed junction",
            )
            self.pinned[pos] = self.contact(i, j, k)
            self.owner.stats["pinned contacts"] += 1
        return self.pinned[pos]

    def long_ranks(self, p, q):
        """Each long contact needs only the number of short contacts before it."""
        i, j = p
        need(i <= q[0] and j <= q[1])
        ranks = []
        while j < q[1]:
            if p[0] < q[0]:
                old = i
                v = (
                    bisect_left(self.starts[0], self.starts[1][j])
                    if self.bits.write
                    else 0
                )
                i = self.bits.number(v)
                need(old <= i <= q[0], "out-of-order contacts")
                self.owner.stats["long ranks"] += 1
            self.fix(i, j)
            self.fix(i, j + 1)
            ranks.append(i)
            j += 1
        return ranks

    def portion(self, lo, hi, positive, freeze):
        p = self.boundary(lo)
        q = self.boundary(hi)
        if freeze:
            self.long_ranks(p, q)
            return
        depth = []
        for k in (0, 1):
            need(p[k] <= q[k])
            d = self.dims[1 - k]
            deltas = [(self.t - v) % d for v in self.phases[k][p[k] : q[k]]]
            depth.append(tuple(d - 1 - v if positive else v for v in deltas))
        return (self.id, p), tuple(depth)

    def trace(self, z=None):
        """Read the whole span after 2-SAT, or directly for a short interior row."""
        m, n = self.counts
        if z is None:
            need(self.id is None)
            ranks = self.long_ranks((0, 0), (m, n))
        i = j = 0
        while i < m or j < n:
            if z is None:
                k = int(j < n and i == ranks[j])
            else:
                k = int(i == m or (j < n and not z[self.id, i, j]))
            yield self.contact(i, j, k)
            i += 1 - k
            j += k


class Line:
    """Full or clipped separator, with separate comparisons on each occupied interval."""

    def __init__(self, owner, axis, t, lo, hi, before=None, after=None):
        self.axis, self.t = axis, t
        self.lo, self.hi = lo, hi
        frame = owner.frame
        self.holes = sorted(
            p[1 - axis] for p in owner.holes if p[axis] == t and lo <= p[1 - axis] < hi
        )
        if before is not None:
            edge = ml.turn(before.rect, 1 - axis)
            lo = edge[0] + edge[2]
        if after is not None:
            hi = ml.turn(after.rect, 1 - axis)[0]
        need(
            self.lo <= lo <= hi <= self.hi and all(lo <= v < hi for v in self.holes),
            "invalid clipping at a junction",
        )
        self.spans = []
        for l, r in intervals(lo, hi, self.holes):
            p, q = point(axis, t, l), point(axis, t, r)
            left = (
                before.reference(p)
                if l == lo and before is not None
                else frame.anchor(p)
            )
            right = (
                after.reference(q) if r == hi and after is not None else frame.anchor(q)
            )
            self.spans.append(Span(owner, axis, t, l, r, left, right, True))
        owner.stats["separators"] += 1

    def pin(self, pos):
        if pos in self.holes:
            return None
        for span in self.spans:
            if span.lo <= pos < span.hi:
                return span.pin(pos)
        raise ValueError("junction in a clipped portion")

    def portion(self, lo, hi, positive, freeze):
        need(self.lo <= lo <= hi <= self.hi)
        left = hi - lo
        result = []
        for span in self.spans:
            l, r = max(lo, span.lo), min(hi, span.hi)
            if l < r:
                result.append(span.portion(l, r, positive, freeze))
                left -= r - l
        need(left == sum(lo <= p < hi for p in self.holes), "uncovered side contacts")
        if not freeze:
            need(left == 0 and len(result) == 1, "non-contiguous collar")
            return result[0]


class Assembly:
    """Run the same transcript for writing from a layout or reading a word."""

    def __init__(self, z, *, raw=None, tiles=None):
        self.z = z
        self.W, self.H, self.a, self.b, n = z
        self.dims = self.a, self.b
        self.k, self.P = parameters(z)
        lower, self.cap = limits_core(*z)
        if raw is not None:
            need(
                type(raw) is bytes
                and 8 * len(raw) >= lower
                and len(raw) <= (self.cap + 7) // 8,
                "word length",
            )
        self.bits = Record(self.W.bit_length(), raw)
        self.stats = Counter()
        self.source = {}
        if self.bits.write:
            need(type(tiles) in (tuple, list) and len(tiles) == n, "source count")
            for t in tiles:
                need(
                    isinstance(t, (tuple, list))
                    and len(t) == 4
                    and all(type(v) is int for v in t),
                    "invalid physical tile",
                )
                ml.reserve(self, set(), self.source, tuple(t), False)
        self.holes = self.vacancies()
        self.frame = Frame(z, tiles, self.holes, self.bits, self.stats)
        self.F = Formula()
        self.spans = []
        self.logical = []
        self.fixed = []
        self.reserved = {}
        self.solution = set()
        self.locations = {}

    def vacancies(self):
        missing = (
            (x, y)
            for x in range(self.W)
            for y in range(self.H)
            if (x, y) not in self.source
        )
        places = set()
        last = (-1, -1)
        for _ in range(self.k):
            i, j = next(missing) if self.bits.write else (0, 0)
            p = self.bits.number(i), self.bits.number(j)
            need(last < p and p[0] < self.W and p[1] < self.H, "unsorted vacancy list")
            places.add(p)
            last = p
        return places

    def stitch(self, block, coarse, V, H):
        l, r, d, u = block
        need(2 * self.b <= min(r - l, u - d) and max(r - l, u - d) < self.P, "spacing")
        corners = []
        for y in (d - 1, u):
            for x in (l - 1, r):
                if x < 0 or x >= self.W or y < 0 or y >= self.H or (x, y) in self.holes:
                    corners.append((0, 0))
                    continue
                c = coarse[x].pin(y) if x in coarse else H[y].pin(x)
                i, j, w, h = c.rect
                corners.append(
                    (i + w - l if x < l else r - i, j + h - d if y < d else u - j)
                )
        sw, se, nw, ne = corners
        border_data = [
            (V.get(l - 1), d + sw[1], u - nw[1]),
            (V.get(r), d + se[1], u - ne[1]),
            (H.get(d - 1), l + sw[0], r - se[0]),
            (H.get(u), l + nw[0], r - ne[0]),
        ]
        dirty = sorted({y for x, y in self.holes if l <= x < r and d <= y < u})
        exceptional = any(
            line and any(lo <= v < hi for v in line.holes)
            for line, lo, hi in border_data
        )
        freeze = bool(dirty or exceptional)
        refs, sides = [], []
        for s, (line, lo, hi) in enumerate(border_data):
            if line is None:
                refs.append(None)
                sides.append(None)
                continue
            answer = line.portion(lo, hi, s % 2 == 0, freeze)
            if not freeze:
                ref, depth = answer
                refs.append(ref)
                sides.append(depth)
        if freeze:
            if dirty:
                need(max(r - l, u - d) <= 4 * self.b, "vacancy outside a fine cell")
                self.stats["fine vacancy cells"] += 1
            else:
                self.stats["exceptional cells"] += 1
            self.fixed.append((block, dirty))
            return

        model = Cell(self.a, self.b, r - l, u - d, sides, corners)
        rename = {}
        for key in model.F.keys:
            s, i, j = key
            ident, (p, q) = refs[s]
            rename[key] = (ident, p + i, q + j)
            need(rename[key] in self.F.keys, "bad sublist comparisons")
        for term in model.F.bans:
            self.F.ban(*((rename[key], value) for key, value in term))
        self.logical.append((l, d, model, rename))
        self.stats["logical cells"] += 1

    def dissection(self):
        X, xx = spacing(self.W, (x for x, y in self.holes), self.a, self.b)
        Y, yy = spacing(self.H, (y for x, y in self.holes), self.a, self.b)
        coarse = {x: Line(self, 0, x, 0, self.H) for x in xx}
        for L, R in intervals(0, self.W, xx):
            inside = [p for p in self.holes if L <= p[0] < R]
            rows = set(yy)
            for x, y in inside:
                rows.update(border(Y, y, 0, self.H))
            horizontal = {}
            for y in sorted(rows):
                left = coarse[L - 1].pin(y) if L else None
                right = coarse[R].pin(y) if R < self.W else None
                horizontal[y] = Line(self, 1, y, L, R, left, right)
            for D, U in intervals(0, self.H, rows):
                columns = set()
                for x, y in inside:
                    if D <= y < U:
                        columns.update(border(X, x, L, R))
                vertical = dict(coarse)
                for x in sorted(columns):
                    lower = horizontal[D - 1].pin(x) if D else None
                    upper = horizontal[U].pin(x) if U < self.H else None
                    vertical[x] = Line(self, 0, x, D, U, lower, upper)
                    self.stats["additional columns"] += 1
                for l, r in intervals(L, R, columns):
                    self.stitch((l, r, D, U), coarse, vertical, horizontal)

    def install(self, rect):
        if rect not in self.solution:
            ml.reserve(self, self.holes, self.reserved, rect, False)
            self.solution.add(rect)

    def endpoint(self, p, adjacent):
        if adjacent in self.reserved:
            t = self.reserved[adjacent]
            return self.locations[t].reference(p)
        need(adjacent in self.holes or adjacent[0] in (-1, self.W), "unknown endpoint")
        return self.frame.anchor(p)

    def vacancy_rows(self):
        """Read short rows against the original fixed collars independently."""
        added = set()
        for (l, r, d, u), dirty in self.fixed:
            for y in dirty:
                self.stats["vacancy rows"] += 1
                marks = [
                    x
                    for x in range(l, r)
                    if (x, y) in self.reserved or (x, y) in self.holes
                ]
                for start, end in intervals(l, r, marks):
                    left = self.endpoint((start, y), (start - 1, y))
                    right = self.endpoint((end, y), (end, y))
                    row = Span(self, 1, y, start, end, left, right, False)
                    for contact in row.trace():
                        x0, y0, w, h = contact.rect
                        need(
                            l <= x0 <= r - w and d <= y0 <= u - h,
                            "interior tile leaves its cell",
                        )
                        self.stats["row contacts"] += 1
                        added.add(contact.rect)
        self.stats["reserved by vacancy rows"] = len(added)
        for rect in sorted(added):
            self.install(rect)

    def complete(self):
        if self.a <= 4:
            for x in sorted({x for x, y in self.holes}):
                tape = Line(self, 0, x, 0, self.H)
                tape.portion(0, self.H, True, True)
            self.fixed.append(((0, self.W, 0, self.H), []))
            self.stats["small-side mode"] = 1
        else:
            self.dissection()
        self.stats["variables"] = len(self.F.keys)
        self.stats["clauses"] = len(self.F.bans)
        # Give the implication search a reproducible traversal order.
        ordered = Formula()
        ordered.keys = sorted(self.F.keys)
        ordered.bans = sorted(self.F.bans, key=sorted)
        z = ordered.solve()
        for span in self.spans:
            for contact in span.trace(z):
                self.install(contact.rect)
                self.locations[contact.rect] = contact
        self.stats["separator tiles"] = len(self.solution)
        self.vacancy_rows()
        self.bits.finish(self.cap)
        self.stats["data bits"] = self.bits.i
        for l, d, model, rename in self.logical:
            order = {k: z[v] for k, v in rename.items()}
            for x, y, w, h in model.placement(order):
                self.stats["logical interiors"] += 1
                self.install((l + x, d + y, w, h))
        for (l, r, d, u), rows in self.fixed:
            remaining = {
                (x, y)
                for x, y in product(range(l, r), range(d, u))
                if (x, y) not in self.holes and (x, y) not in self.reserved
            }
            extra = stair_reader.tile(remaining, self.a, self.b)
            need(extra is not None, "no completion")
            self.stats["tiler completions"] += len(extra)
            for rect in extra:
                self.install(rect)
        need(
            len(self.solution) == self.z.n
            and len(self.reserved) + self.k == self.W * self.H,
            "incorrect total area",
        )
        return sorted(self.solution)


def encode_core(W, H, a, b, n, tiles, stats=None):
    """Encode physical (x,y,w,h) tiles on a supported, normalized kernel."""
    owner = Assembly(wk.Instance(W, H, a, b, n), tiles=tiles)
    owner.complete()
    if stats is not None:
        stats.update(owner.stats)
    return bytes(owner.bits.raw)


def decode_core(W, H, a, b, n, raw, stats=None):
    """Return physical kernel tiles on success, or None on rejection."""
    if type(raw) is not bytes:
        return None
    try:
        owner = Assembly(wk.Instance(W, H, a, b, n), raw=raw)
        tiles = owner.complete()
        if stats is not None:
            stats.update(owner.stats)
        return tiles
    except (
        ValueError,
        ArithmeticError,
        AssertionError,
        KeyError,
        IndexError,
        StopIteration,
    ):
        return None


def _turn(g, flip):
    x, y, w, h, c, r = g
    return wk.Grid(y, x, h, w, r, c) if flip else wk.Grid(*g)


def _prepare(A, B, u, v, n):
    plan = wk.reduce_pallet(A, B, u, v, n)
    if plan.answer is not None:
        return plan, plan.core, False, "arithmetic"
    w, h, a, b, n = plan.core
    z = wk.Instance(max(w, h), min(w, h), a, b, n)
    if z.H < a * b:
        branch = "strands"
    elif (
        z.H // (a * b) <= 3 * wk.LARGE_WALL * a
        and z.W * z.H <= 30 * wk.LARGE_WALL**2 * z.waste * (a * b) ** 2
    ):
        branch = "assembly"
    else:
        branch = "marked lines"
    return plan, z, w < h, branch


def branch(A, B, u, v, n):
    """Identify the deterministic branch without reading a word."""
    return _prepare(A, B, u, v, n)[-1]


def _strand_cap(k):
    from short_strands import bit_bound

    return (
        2
        + 3 * (2 + 2 * k) * (1 + 2 * k).bit_length()
        + (1 + 2 * k) * (16 * (k + 1) + 1).bit_length()
        + bit_bound(k)
        + 1
    )


def encode(A, B, u, v, n, grids, stats=None):
    """Write a certificate from grids on the kernel in its native axis order."""
    X = (A, B, u, v, n)
    plan, z, flip, mode = _prepare(*X)
    if mode in ("arithmetic", "marked lines"):
        return ml.encode(*X, grids)
    need(wk.check_grids(plan.core, grids), "invalid source grids")
    core = [_turn(g, flip) for g in grids]
    if mode == "assembly":
        tiles = [
            (x + i * w, y + j * h, w, h)
            for x, y, w, h, c, r in core
            for i, j in product(range(c), range(r))
        ]
        return encode_core(*z, tiles, stats=stats)
    import movable_strands as mv
    from phase_strands import Layout

    filled = set()
    for x, y, w, h, c, r in core:
        filled.update(product(range(x, x + c * w), range(y, y + r * h)))
    holes = tuple(
        (x, y, 1, 1) for x, y in product(range(z.W), range(z.H)) if (x, y) not in filled
    )
    word = mv.encode(z, (mv.Spec(1, 1),) * z.waste, Layout(tuple(core), holes)) + "1"
    need(len(word) <= _strand_cap(z.waste), "strand count")
    word += "0" * (-len(word) % 8)
    return bytes(int(word[i : i + 8], 2) for i in range(0, len(word), 8))


def decode(A, B, u, v, n, raw, stats=None):
    """Return original-coordinate grids, () for arithmetic YES, or None."""
    if type(raw) is not bytes:
        return None
    try:
        X = (A, B, u, v, n)
        plan, z, flip, mode = _prepare(*X)
        if mode == "arithmetic":
            return () if plan.answer and not raw else None
        if mode == "assembly":
            T = decode_core(*z, raw, stats=stats)
            if T is None:
                return None
            grids = [_turn((*rect, 1, 1), flip) for rect in T]
        elif mode == "strands":
            import movable_strands as mv

            need(
                z.waste <= 8 * len(raw) and len(raw) <= (_strand_cap(z.waste) + 7) // 8
            )
            need(raw and raw[-1])
            bits = "".join(format(v, "08b") for v in raw).rstrip("0")
            need(len(bits) <= _strand_cap(z.waste))
            T = mv.read_pallet(*z, bits[:-1], max_edits=0)
            grids = [_turn(g, flip) for g in T]
        else:
            grids = ml.decode(*X, raw)
            if grids is None:
                return None
        return tuple(plan.lift(grids))
    except (
        ValueError,
        ArithmeticError,
        AssertionError,
        KeyError,
        IndexError,
        StopIteration,
    ):
        return None


def verify(A, B, u, v, n, raw):
    return decode(A, B, u, v, n, raw) is not None


def main():
    import argparse
    from pathlib import Path

    def integer(text):
        return int(text, 2 if text.lower().startswith("0b") else 10)

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("A", "B", "u", "v", "n"):
        parser.add_argument(name, type=integer)
    parser.add_argument(
        "--word", type=Path, required=True, help="path to a hexadecimal certificate"
    )
    args = parser.parse_args()
    try:
        data = bytes.fromhex(args.word.read_text("ascii"))
    except ValueError:
        print("rejected")
        return
    stats = Counter()
    result = decode(args.A, args.B, args.u, args.v, args.n, data, stats=stats)
    if result is None:
        print("rejected")
    elif not result:
        print("accepted by arithmetic")
    else:
        description = (
            f"{args.n} tiles"
            if args.n.bit_length() <= 128
            else f"{args.n.bit_length()}-bit tile count"
        )
        print("accepted", description, "|", len(result), "original grids")
        if stats:
            print(
                stats["data bits"],
                "data bits |",
                stats["variables"],
                "comparisons |",
                stats["clauses"],
                "clauses",
            )


if __name__ == "__main__":
    main()
