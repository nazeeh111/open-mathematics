"""Indexed construction in two projections for the matching-areas theorem.

Run alongside cyclic.py, large.py and paired.py from 14-pallet-loading.
All entries use normalized coordinates. Only expand small programs through
replay_areas.py. The arithmetic decision procedure in inverse_areas.py uses
the standard library alone.
"""
from dataclasses import dataclass, replace
from math import gcd, isqrt
from itertools import chain

from large import Plan, Step, x, y
from paired import _List

from inverse_areas import (PANEL, check_dag, collections, direct_runs,
                           dissection_order, inverse_data, make_dag, pair_layout,
                           walk, waste)


def _require(ok, what):
    if not ok:
        raise ArithmeticError(what)


@dataclass(frozen=True)
class Progression:
    """Terminals first + j*stride no larger than last."""
    first: int
    last: int
    stride: int

    def count(self, end):
        return max(0, 1 + (min(self.last, end) - self.first) // self.stride)


def _parts(runs):
    start = 0
    for q, step in runs:
        if q and step:
            yield Progression(start + step, start + q * step, step)
            start += q * step


def _meet(a, b):
    lo, hi = max(a.first, b.first), min(a.last, b.last)
    d = gcd(a.stride, b.stride)
    if hi < lo or (a.first - b.first) % d:
        return None
    m = b.stride // d
    i = (b.first - a.first) // d * pow(a.stride // d, -1, m) % m
    t = a.first + i * a.stride
    stride = a.stride * m
    return Progression(lo + (t - lo) % stride, hi, stride)


class Ends:
    """Rank and select on two ordered lists of runs truncated at a shared end."""
    def __init__(self, runs):
        a, b = self.a, self.b = tuple(tuple(_parts(row)) for row in runs)
        self.coincidences = []
        self.stop = min(a[-1].last if a else 0, b[-1].last if b else 0)
        i = j = 0
        while i < len(a) and j < len(b):
            joint = _meet(a[i], b[j])
            if joint and joint.count(self.stop):
                self.coincidences.append(joint)
            if a[i].last < b[j].last:
                i += 1
            else:
                j += 1
        self.count = self.rank(self.stop)

    def rank(self, position):
        return (sum(q.count(position) for q in chain(self.a, self.b))
                - sum(q.count(position) for q in self.coincidences))

    def cut(self, k):
        if not 0 <= k <= self.count:
            raise IndexError(k)
        lo, hi = 0, self.stop
        while lo < hi:
            m = (lo + hi) // 2
            if self.rank(m) < k:
                lo = m + 1
            else:
                hi = m
        return lo


def _state(rectangles, sign, D, completed, *, issue=False):
    """Remove complete direct columns in one cut per box, then part of a column."""
    owner = _List(rectangles, sign)
    for whole in owner.original:
        q = whole.w // D
        advance = min(completed, q * whole.h)
        completed -= advance
        n, tail = divmod(advance, whole.h)
        active, done = owner.right(whole, D * n)
        if done:
            owner.pop(done)
        if tail or (issue and n < q):
            _, piece = owner.right(active, D)
            piece, upper = owner.top(piece, tail)
            if upper:
                owner.pop(upper)
            return owner, piece
    if completed or issue:
        raise IndexError("bad position in the full strips")
    return owner, None


@dataclass(frozen=True)
class Block:
    """Grid of equal packets or a single narrow corner, width cut by binary digits."""
    piece: object
    nx: int
    ny: int
    flip: bool = False

    def widths(self):
        t = self.piece.w
        while t:
            d = 1 << (t.bit_length() - 1)
            yield d
            t -= d

    def runs(self):
        if self.nx:
            yield self.nx * self.ny, self.piece.w // self.nx * (self.piece.h // self.ny)
        else:
            for d in self.widths():
                yield 1, d * self.piece.h

    def access(self, owner, start):
        p = self.piece
        if not self.nx:
            left = p.w
            for d in self.widths():
                if start < d * p.h:
                    p, done = owner.right(p, p.w - left)
                    if done:
                        owner.pop(done)
                    _, p = owner.right(p, d)
                    break
                left -= d
                start -= d * p.h
        else:
            w, h = p.w // self.nx, p.h // self.ny
            cols, start = divmod(start, w * p.h)
            rows, start = divmod(start, w * h)
            p, done = owner.right(p, cols * w)
            if done:
                owner.pop(done)
            _, p = owner.right(p, w)
            p, done = owner.top(p, rows * h)
            if done:
                owner.pop(done)
            _, p = owner.top(p, h)
        packet = Packet(owner, p, self.flip)
        q, r = divmod(start, packet.width)
        for size in (q * packet.width, r):
            if size:
                owner.pop(packet.take(size))
        return packet


def _blocks(owner, D):
    for rect in tuple(owner.items):
        q, l = divmod(rect.w, D)
        k, d = divmod(rect.h, D)
        left, right = owner.right(rect, q * D)
        if right:
            lower, main = owner.top(right, k * D)
            if main:
                yield Block(main, q, k)
            if lower:
                yield Block(lower, q, 1)
        if left:
            corner, top = owner.top(left, k * D)
            if top:
                yield Block(top, 1, k, True)
            if corner:
                yield Block(corner, 0, 0)


def _next_packet(owner, D, start):
    for block in tuple(_blocks(owner, D)):
        size = block.piece.w * block.piece.h
        if start < size:
            return block.access(owner, start)
        start -= size
        owner.pop(block.piece)
    raise IndexError("bad position in the residual matching")


class Packet:
    """Read a rectangle in rows from the upper right, with optional axis swap."""
    def __init__(self, owner, part, flip=False):
        self.source = owner
        self.flip = flip
        self.width = part.h if flip else part.w
        self.left = self.width
        self.area = part.w * part.h
        self.rows = part
        self.tail = None

    def take(self, n):
        """Extract the next rectangle, whole rows or part of one row."""
        _require(0 < n <= self.area, "an interval crossed a packet end")
        rows = self.source.right if self.flip else self.source.top
        columns = self.source.top if self.flip else self.source.right
        self.area -= n
        if self.tail is None and n % self.width == 0:
            self.rows, part = rows(self.rows, n // self.width)
        else:
            _require(n <= self.left, "invalid partial-row cut")
            if self.tail is None:
                self.rows, self.tail = rows(self.rows, 1)
            self.tail, part = columns(self.tail, n)
            self.left = self.left - n if n < self.left else self.width
        return part


def _intersect(short, long, n):
    w, W = short.width, long.width
    _require(0 < n <= min(short.area, long.area) and W % w == 0, "packet widths")
    pairs = []

    def partial(k):
        while k:
            t = (k // w) * w if short.left == w and k >= w else min(k, short.left)
            pairs.append((short.take(t), long.take(t)))
            k -= t

    if long.left < W:
        first = min(n, long.left)
        partial(first)
        n -= first
    q, last = divmod(n, W)
    if q and short.left == w:
        pairs.append((short.take(q * W), long.take(q * W)))
    elif q:
        # A large complete row receives the two small end pieces. The other
        # q-1 rows are paired together, without disturbing the reading order.
        left = short.left
        s0, l0 = short.take(left), long.take(left)
        pairs.append((s0, l0))
        big_s = short.take((q - 1) * W) if q > 1 else None
        if W > w:
            pairs.append((short.take(W - w), long.take(W - w)))
        pairs.append((short.take(w - left), long.take(w - left)))
        if q > 1:
            pairs.append((big_s, long.take((q - 1) * W)))
    partial(last)
    _require(1 <= len(pairs) <= 10, "pair count")
    return pairs


@dataclass(frozen=True)
class Patch:
    layout: object
    flip: bool = False

    @property
    def residues(self):
        w, h = self.layout.size
        return (h, w) if self.flip else (w, h)

    def draw(self, out, X, Y):
        a, b = self.layout.neg, self.layout.pos
        p = a * b
        w, h = self.residues
        out.rectangle(X, Y, p + w, p)
        out.rectangle(X + p + w, Y, p, p + h)
        out.rectangle(X + p, Y + p + h, p + w, p)
        out.rectangle(X, Y + p, p, p + h)
        x0, y0 = X + p, Y + p
        dag = make_dag(self.layout)
        _require(check_dag(*self.layout.size, a, b, self.layout.loss, dag),
                 "recursive local packing")
        if out.plan.compress:
            # The outer sweep checks the entire rectangle as an excluded box.
            # Its interior is verified by the independent local checker above.
            out.holes.append((x0, out.plan.H - y0 - h if out.turned else y0, w, h))
            out.plan.children.append((self.layout.loss, len(dag)))
        else:
            for leaf in walk(dag):
                l, d, w, h = leaf.x, leaf.y, leaf.w, leaf.h
                if self.flip:
                    l, d, w, h = d, l, h, w
                if leaf.tag == -1:
                    y1 = out.plan.H - y0 - d - h if out.turned else y0 + d
                    out.holes.append((x0 + l, y1, w, h))
                else:
                    out.rectangle(x0 + l, y0 + d, w, h)


@dataclass(frozen=True)
class FilledStep(Step):
    local: Patch

    def reflect(self, transpose=False):
        other = super().reflect(transpose)
        return FilledStep(other.before, other.after, other.g, other.c, other.d,
                          replace(self.local, flip=self.local.flip != transpose))



def _source(W, H, m, k, b):
    boxes, sig = collections(W, H, m, k, b)
    return boxes, (() if sig > 0 else y(-boxes[0][1]) + x(-boxes[0][0]))


class AreaPlan(Plan):
    """Access transitions on a normalized board in either wall order.

    W, H and all emitted steps use landscape coordinates. If transpose is
    true, the dissection reads the shorter wall first. The two source lists
    and the pairs returned with each group retain those reading coordinates.
    """
    state_limit = 10**5
    conjugator_limit = 4 * 10**5
    packet = 10**15

    def __init__(self, W, H, a, b, *, compress=True):
        if (not all(type(v) is int and v > 0 for v in (W, H, a, b))
                or not 2 <= a < b or gcd(a, b) != 1):
            raise ValueError("expected positive walls and normalized 2 <= a < b")
        self.W, self.H, self.a, self.b = max(W, H), min(W, H), a, b
        W, H, budget = dissection_order(W, H, a, b)
        self.transpose = W < H
        self.compress, self.children = compress, []
        self.k = waste(W, H, a, b)
        self.neg, _, _, self.D = inverse_data(a, b)
        self.sources = tuple(_source(W, H, m, self.k, b) for m in (a, b))
        self.first, self.last = x(self.W) + y(self.H), y(self.H) + x(self.W)
        self._source_first, self._source_last = x(W) + y(H), y(H) + x(W)
        self.full = Ends([direct_runs(rects, self.D) for rects, _ in self.sources])
        rows = []
        for rects, sign in self.sources:
            owner, _ = _state(rects, sign, self.D, self.full.stop)
            rows.append([t for block in _blocks(owner, self.D) for t in block.runs()])
        self.rest = Ends(rows)
        _require(self.full.stop * self.D + self.rest.stop == self.k,
                 "incorrect matched mass")
        self.count = max(1, self.full.count + 10 * self.rest.count)
        _require(self.count <= budget, "step estimate exceeded")

    @property
    def panels(self):
        base = PANEL * self.a * self.b
        l = min(isqrt(self.count - 1) + 1, self.H // base)
        if l < 1 or self.W * self.H < self.count * base**2:
            raise ValueError("insufficient space for panel replay")
        return l, (((self.count - 1) // (l * l) + 1) | 1)

    def group(self, index):
        """One direct cut or the at most ten moves at a residual overlap.

        The return value is a tuple of (step, pair of pieces or None).
        The shorter final list is padded with idle transitions.
        """
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        if not self.k:
            return ((Step(self.first, self.last, (), 0, 0), None),)
        if index < self.full.count:
            direct = True
            start, end = self.full.cut(index), self.full.cut(index + 1)
            states = [_state(*source, self.D, start, issue=True) for source in self.sources]
            (left, u), (right, v) = states
            u = left.top(u, end - start)[1]
            v = right.top(v, end - start)[1]
            pairs = [(u, v)]
            base, capacity = index, 1
        else:
            direct = False
            j = (index - self.full.count) // 10
            start, end = self.rest.cut(j), self.rest.cut(j + 1)
            left, right = [_state(*source, self.D, self.full.stop)[0] for source in self.sources]
            A, B = [_next_packet(ledger, self.D, start) for ledger in (left, right)]
            if A.width <= B.width:
                pairs = _intersect(A, B, end - start)
            else:
                pairs = [(v, u) for u, v in _intersect(B, A, end - start)]
            base, capacity = self.full.count + 10 * j, 10

        def state():
            return self._lift(left.global_word(), right.global_word()) + self._source_last

        before = self._source_first if base == 0 else state()
        answer = []
        for u, v in pairs:
            _require(u.w * u.h == v.w * v.h, "projection pair area")
            ga, gb = left.pop(u), right.pop(v)
            after = state()
            if direct:
                _require((u.w, u.h) == (v.w, v.h), "direct mismatch")
                t = Step(before, after, self._lift(ga, gb), u.w, u.h)
            else:
                z = pair_layout(self.a, self.b, (u.w, u.h), (v.w, v.h))
                if self.neg == self.a:
                    ga += x(u.w) + y(u.h)
                else:
                    gb += x(v.w) + y(v.h)
                t = FilledStep(before, after, self._lift(ga, gb), *z.size, Patch(z))
            _require(t.valid(self.a, self.b, self.state_limit, self.conjugator_limit),
                     "invalid projected transition")
            answer.append((t, (u, v)))
            before = after
        _require(max(left.maximum, right.maximum) <= 64 and max(left.depth, right.depth) <= 16,
                 "pending factors or prefix length")
        while len(answer) < capacity:
            answer.append((Step(before, before, (), 0, 0), None))
        if base + capacity == self.count:
            _require(before == self._source_last, "unfinished word")
        if self.transpose:
            answer = [(step.reflect(transpose=True), pair) for step, pair in answer]
            _require(all(step.valid(self.a, self.b, self.state_limit, self.conjugator_limit)
                         for step, _ in answer), "invalid transposed transition")
        return tuple(answer)

    def step(self, index, turned=False):
        j = 0 if index < self.full.count else (index - self.full.count) % 10
        t = self.group(index)[j][0]
        return t.reflect() if turned else t

    def all_groups(self, limit=20000):
        """Explicit test walk, refusing large schedules."""
        if self.count > limit:
            raise ValueError("use indexed access for long schedules")
        k = 0
        while k < self.count:
            group = self.group(k)
            yield from group
            k += len(group)
