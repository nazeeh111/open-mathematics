"""Realize two projections as ordinary grids, without expanding either list.

The original inputs are A,B,a,b,n. Blocks use reduced units after division
by the gcd, on the same axes as the input. A horizontal block (i,c,y,d)
specifies d abutting short intervals starting at y for each of c sampled
columns, starting at index i. Vertical blocks use sampled rows and x.

All positions and indices start at zero, and intervals are half open.
"""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from itertools import combinations, pairwise

from cyclic import Grid, normalized, verify_grids


class _Impossible(Exception):
    """Invalid or incompatible projection data."""


def _check(condition):
    if not condition:
        raise _Impossible


def _blocks(data):
    _check(type(data) in (list, tuple))
    for z in data:
        _check(
            type(z) in (list, tuple) and len(z) == 4 and all(type(x) is int for x in z)
        )
    return tuple(tuple(z) for z in data)


@dataclass
class _Piece:
    start: int
    stop: int
    offset: int


class _Axis:
    def __init__(self, length, cross, a, b, residue, blocks, opposite):
        _check(type(residue) is int and 0 <= residue < b)
        self.a, self.b, self.p = a, b, residue
        self.length = length
        self.count = (length + b - 1 - residue) // b
        self.blocks = blocks
        self.total = 0
        marks = {-1, self.count - 1}
        for i, c, y, d in blocks:
            _check(
                length >= b
                and 0 <= i < i + c <= self.count
                and 0 <= y < y + a * d <= cross
            )
            marks.update((i - 1, i + c - 1))
            self.total += c * d
        for (i, c, y, d), (j, e, z, f) in combinations(blocks, 2):
            _check(
                max(i, j) >= min(i + c, j + e) or max(y, z) >= min(y + a * d, z + a * f)
            )
        cuts = {0, 1, b, b - residue, length - self.at(self.count - 1)}
        for _, _, x, d in opposite:
            for end in (x, x + d * a):
                i, z = divmod(end - residue, b)
                cuts.add(z)
                marks.add(i)
                if z == 0:
                    marks.add(i - 1)
        self.cuts = sorted(cuts)
        self.marks = sorted(z for z in marks if -1 <= z < self.count)
        self.keep = sorted(
            {i for z in self.marks for i in (z, z + 1) if 0 <= i < self.count}
        )
        # Both sample columns bounding a channel belong to it.
        self.channels = [
            (self.at(l + 1), self.at(r) + 1, l + 1)
            for l, r in pairwise(self.marks)
            if r > l + 1
        ]
        self.runs = {
            i: sorted((y, y + a * d) for k, c, y, d in blocks if k <= i < k + c)
            for i in self.keep
        }
        self.selected = {i: {} for i in self.keep}
        self.extra = {i: [] for i in self.keep}

    def at(self, i):
        return self.p + i * self.b

    def hits(self, i, c, lo, hi):
        k = max(i, -((self.p - lo) // self.b))
        return k < i + c and self.at(k) < hi

    def windows(self, other):
        """Return intervals at which to keep opposite slots explicitly."""
        self.limit = 3 + (len(self.keep) + 1) * (len(other.keep) * self.a + 1)

        def split(lo, hi):
            if hi - lo < self.limit:
                yield lo, hi
            else:
                yield lo, lo + 1
                yield hi - 1, hi

        for i in self.marks:
            base = self.at(i)
            for left, right in pairwise(self.cuts):
                if 0 <= base + left < self.length:
                    yield from split(base + left, base + right)
        for lo, hi, _ in self.channels:
            yield from split(lo, hi)

    def select(self, other, problem):
        windows = tuple(other.windows(self))
        for i in self.keep:
            slots = self.selected[i]
            sample = self.at(i)
            for y, z in self.runs[i]:
                for lo, hi in windows:
                    if y >= hi or lo >= z:
                        continue
                    start = y + max(0, (lo - y) // self.a) * self.a
                    for t in range(start, min(z, hi), self.a):
                        if t in slots:
                            continue
                        # Every selected interval is attached to one sample.
                        low = max(1, self.b - sample)
                        high = min(self.b, self.length - sample)
                        for begin, end, j in other.channels:
                            if t >= end or t + self.a <= begin:
                                continue
                            for L, U in other.runs[j]:
                                if U <= sample:
                                    low = max(low, U + self.b - sample)
                                elif L > sample:
                                    high = min(high, L - sample)
                                else:
                                    raise _Impossible
                        slots[t] = problem.variable(low, high)
        for i, j in pairwise(self.keep):
            right = self.selected[j]
            keys = sorted(right)
            for t, k in self.selected[i].items():
                q = bisect_right(keys, t - self.a)
                while q < len(keys) and keys[q] < t + self.a:
                    problem.edges.append((k, right[keys[q]]))
                    q += 1

    def assign(self, values):
        for slots in self.selected.values():
            for start, k in slots.items():
                slots[start] = _Piece(start, start + self.a, values[k])

    def slot(self, i, x):
        """Selected short slot at coordinate x. The run start gives its phase."""
        for lo, hi in self.runs[i]:
            if lo <= x < hi:
                return self.selected[i][lo + (x - lo) // self.a * self.a]
        return None

    def pieces(self, i):
        yield from self.selected[i].values()
        yield from self.extra[i]

    def bridge(self, lo, hi, clock):
        """Fill the slots hidden between two selected columns (or rows).

        The supplied offset at each end is fixed. At a given coordinate
        the active rows are unchanged. Each can jump to its last value
        once, at a boundary between adjacent short members.
        """
        active = []
        for i in self.keep:
            first = self.slot(i, lo)
            last = self.slot(i, hi - 1)
            if first is not None:
                active.append((i, first, last))
        down = [t for t in active if t[1].offset >= t[2].offset]
        up = [t for t in reversed(active) if t[1].offset < t[2].offset]
        for i, first, last in down + up:
            start = first.stop
            end = last.start
            if first.offset == last.offset:
                if start < end:
                    self.extra[i].append(_Piece(start, end, first.offset))
                continue
            clock += 1 + (start - clock - 1) % self.a
            if not start <= clock <= end:
                raise ArithmeticError("missed a short-slot boundary")
            if start < clock:
                self.extra[i].append(_Piece(start, clock, first.offset))
            if clock < end:
                self.extra[i].append(_Piece(clock, end, last.offset))
        return clock

    def restore_marked(self, other):
        """Fill the opposite runs on this axis and reschedule transfers."""
        times = {}
        marks = set(self.marks)
        for left, right in pairwise(self.cuts):
            if right - left < self.limit:
                continue
            clock = left
            for i in (*self.keep, self.count):
                base = self.at(i - 1)
                if i - 1 in marks and 0 <= base + left < self.length:
                    clock = other.bridge(base + left, base + right, base + clock) - base
                clock += 1
                if clock >= right:
                    raise ArithmeticError("transfer exceeds its time slab")
                times[i, left] = clock
        # A whole group at one sampled index moves at the same time.
        for i in self.keep:
            for piece in self.pieces(i):
                z = piece.offset
                left = self.cuts[bisect_right(self.cuts, z) - 1]
                if z != left:
                    piece.offset = times.get((i, left), z)

    def restore_channels(self, other):
        for lo, hi, _ in self.channels:
            if hi - lo >= self.limit:
                other.bridge(lo, hi, lo)

    def emit(self, transpose):
        """One grid per constant offset run copied over consecutive samples."""
        for i, next_i in pairwise((*self.keep, self.count)):
            run = []
            for z in sorted(self.pieces(i), key=lambda piece: piece.start):
                if run and run[-1].stop == z.start and run[-1].offset == z.offset:
                    run[-1].stop = z.stop
                else:
                    run.append(z)
            for z in run:
                x, y = self.at(i) + z.offset - self.b, z.start
                c, d = next_i - i, (z.stop - z.start) // self.a
                if transpose:
                    yield Grid(y, x, self.a, self.b, d, c)
                else:
                    yield Grid(x, y, self.b, self.a, c, d)


class _Problem:
    """Integer order constraints and disjunctions of two threshold literals."""

    def __init__(self):
        self.bounds = []
        self.edges = []
        self.clauses = []

    def variable(self, lo, hi):
        _check(lo <= hi)
        self.bounds.append((lo, hi))
        return len(self.bounds) - 1

    def mixed(self, X, Y):
        # The literal (k,t,neg) says [variable k >= t] XOR neg.
        def miss(k, s, x):
            if x + X.a <= s:
                return (k, x + X.a - s + X.b, False)
            if x > s:
                return (k, x - s + 1, True)
            return None

        def simplify(lit):
            if lit is None:
                return False
            k, t, neg = lit
            lo, hi = self.bounds[k]
            if lo >= t:
                return not neg
            if hi < t:
                return neg
            return lit

        for i in X.keep:
            p = X.at(i)
            for j in Y.keep:
                r = Y.at(j)
                vertical = [
                    (x, k)
                    for x, k in Y.selected[j].items()
                    if x < p + X.b and x + X.a > p - X.b + 1
                ]
                for y, h in X.selected[i].items():
                    if y >= r + X.b or y + X.a <= r - X.b + 1:
                        continue
                    for x, v in vertical:
                        first = simplify(miss(h, p, x))
                        if first is True:
                            continue
                        second = simplify(miss(v, r, y))
                        if second is True:
                            continue
                        _check(first or second)
                        self.clauses.append((first or second, second or first))

    def solve(self):
        # Keep the lower bound and all mixed thresholds on each variable.
        # Propagate choices along order edges. Rounding down then preserves
        # order as well as every mixed literal.
        choices = [{low} for low, _ in self.bounds]
        for pair in self.clauses:
            for k, t, _ in pair:
                choices[k].add(t)
        for k, j in sorted(self.edges):
            if not k < j:
                raise ArithmeticError("order vertices are not topological")
            lo, hi = self.bounds[j]
            choices[j].update(t for t in choices[k] if lo < t <= hi)
        levels = [sorted(z) for z in choices]
        bases = []
        size = 2
        for z in levels:
            bases.append(size)
            size += 2 * (len(z) - 1)
        graph = [[] for _ in range(size)]

        def literal(k, t, neg=False):
            i = bisect_left(levels[k], t)
            if i == 0:
                v = 1
            elif i == len(levels[k]):
                v = 0
            else:
                v = bases[k] + 2 * (i - 1)
            return v ^ neg

        def imply(x, y):
            graph[x].append(y)
            graph[y ^ 1].append(x ^ 1)

        imply(0, 1)
        for k, z in enumerate(levels):
            for t, u in pairwise(z):
                imply(literal(k, u), literal(k, t))
        for k, j in self.edges:
            for t in levels[k]:
                imply(literal(k, t), literal(j, t))
        for one, two in self.clauses:
            imply(literal(*one) ^ 1, literal(*two))

        # Iterative Kosaraju. Complementing all vertices reverses all edges.
        finish = []
        seen = set()
        for start in range(size):
            if start in seen:
                continue
            work = [start]
            while work:
                x = work.pop()
                if x < 0:
                    finish.append(~x)
                elif x not in seen:
                    seen.add(x)
                    work.append(~x)
                    work.extend(graph[x])
        comp = [-1] * size
        for index, start in enumerate(reversed(finish)):
            if comp[start] >= 0:
                continue
            work = [start]
            comp[start] = index
            while work:
                x = work.pop()
                for target in graph[x ^ 1]:
                    y = target ^ 1
                    if comp[y] < 0:
                        comp[y] = index
                        work.append(y)
        _check(all(comp[x] != comp[x + 1] for x in range(0, size, 2)))
        return [
            max(t for t in z if comp[(v := literal(k, t))] > comp[v ^ 1])
            for k, z in enumerate(levels)
        ]


def _matches(axis, grids, transpose):
    # The verified grids and input blocks each have disjoint supports.
    # In (sample index, physical short coordinate) space containment is
    # equality of intersection areas. Consecutive slots are forced there.
    total = 0
    for g in grids:
        if transpose:
            x, y, c, d = g.y, g.x, g.rows, g.columns
        else:
            x, y, c, d = g.x, g.y, g.columns, g.rows
        i = -((axis.p - x) // axis.b)
        end = y + d * axis.a
        covered = 0
        for j, e, z, f in axis.blocks:
            cols = max(0, min(j + e, i + c) - max(i, j))
            rows = max(0, min(end, z + f * axis.a) - max(y, z))
            covered += cols * rows
        if covered != c * d * axis.a:
            return False
        total += c * d
    return total == axis.total


def realize(A, B, u, v, n, p, t, horizontal, vertical):
    """Return two tuples of grids realizing all slots, or None on rejection.

    The inputs and projections have the convention of verify_projections.
    Even when n is smaller, all slots in the description must fit. The
    two tuples distinguish orientations also for unit squares. Returned
    coordinates are normalized. A failure does not reject other projections.
    """
    W, H, a, b, _ = normalized(A, B, u, v, n)
    a, b = sorted((a, b))
    try:
        h, vblocks = _blocks(horizontal), _blocks(vertical)
        X = _Axis(W, H, a, b, p, h, vblocks)
        Y = _Axis(H, W, a, b, t, vblocks, h)
        _check(n <= X.total + Y.total and (X.total + Y.total) * a * b <= W * H)
        for i, c, y, d in h:
            for j, e, x, f in vblocks:
                _check(not (X.hits(i, c, x, x + f * a) and Y.hits(j, e, y, y + d * a)))
        problem = _Problem()
        X.select(Y, problem)
        Y.select(X, problem)
        problem.mixed(X, Y)
        values = problem.solve()
    except _Impossible:
        return None
    X.assign(values)
    Y.assign(values)
    X.restore_marked(Y)
    Y.restore_marked(X)
    X.restore_channels(Y)
    Y.restore_channels(X)
    first, second = tuple(X.emit(False)), tuple(Y.emit(True))
    if not (
        verify_grids(A, B, u, v, n, first + second)
        and _matches(X, first, False)
        and _matches(Y, second, True)
    ):
        raise ArithmeticError(
            "reconstructed grids differ from the supplied projections"
        )
    return first, second
