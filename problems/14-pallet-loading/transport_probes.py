"""Polynomial-bit decoder for path labels with binary run lengths.

Coordinates are normalized integer units. Each hole is (x,y,width,height).
An accepted record supplies compatible path labels on all prescribed
perimeters. It does not establish the existence of a physical tiling.
"""

from itertools import combinations, pairwise
from math import gcd

from transport_copies import Copies, check
from transport_words import Group, Rope


def _edges(rect):
    x, y, w, h = rect
    return (
        (x, y, x + w, y),
        (x, y, x, y + h),
        (x + w, y, x + w, y + h),
        (x, y + h, x + w, y + h),
    )


def _contacts(one, two):
    for l, b, r, t in _edges(one):
        for x, y, u, v in _edges(two):
            if max(l, x) <= min(r, u) and max(b, y) <= min(t, v):
                yield max(l, x), max(b, y)


def _route(rect, p):
    x, y, w, h = rect
    i, j = p
    if x <= i <= x + w and y <= j <= y + h:
        if i in (x, x + w) or y == j:
            return ((x, y), (i, y), p)
        if j == y + h:
            return ((x, y), (x, j), p)
    return None


def _contour(rect):
    x, y, w, h = rect
    return ((x, y), (x, y + h), (x + w, y + h), (x + w, y), (x, y))


class Board:
    def __init__(self, W, H, a, b, holes):
        check(all(type(t) is int for t in (W, H, a, b)))
        check(min(W, H) > 0 and 2 <= a < b and gcd(a, b) == 1)
        check(type(holes) in (list, tuple))
        for z in holes:
            check(
                type(z) in (list, tuple)
                and len(z) == 4
                and all(type(t) is int for t in z)
            )
            x, y, u, v = z
            check(u > 0 and v > 0 and x >= 0 and y >= 0 and x + u <= W and y + v <= H)
        self.holes = tuple(tuple(z) for z in holes)
        for (x, y, u, v), (i, j, r, s) in combinations(self.holes, 2):
            check(x + u <= i or i + r <= x or y + v <= j or j + s <= y)
        self.wall = (0, 0, W, H)
        self.a, self.b = a, b
        self.n = 10 + W * H + W + H + a + b
        self.q = H // (a * b)
        self.unit = all(z[2:] == (1, 1) for z in self.holes)
        self.limit = (1 << 16) * self.n**2
        self.width = self.limit.bit_length()

    def cap(self, d):
        t = len(self.holes)
        excess = self.q * t // d if self.unit else self.q * t
        return 4096 * min(self.n, 2 + t + excess)


class System:
    """One compressed representation with prescribed perimeter values."""

    def __init__(self, board, d, phrases, spans):
        self.board, self.d = board, d
        self.g = g = Group(d)
        self.r = r = g.rope
        self.rect = (board.wall,) + board.holes
        check(len(phrases) <= board.cap(d) and len(spans) == len(board.holes))
        check(sum(p[0] for p in phrases) <= board.limit)
        scheme = Copies(phrases)
        raw = Rope()
        stream = scheme.grammar(raw)
        pieces = []
        for s, t, a, b in spans:
            pieces.append(raw.join(raw.slice(stream, s, t), raw.slice(stream, a, b)))
        values = {0: 0}
        h = board.a * board.b // d
        for node, (u, v, letter) in enumerate(raw.nodes[1:], 1):
            if u:
                values[node] = r.join(values[u], values[v])
            else:
                j, c = letter
                values[node] = r.combine(
                    (g.step(0, j), g.step(1, c * h), g.step(0, -j))
                )
        self.given = [0]
        for word, (x, y, _, _) in zip(pieces, board.holes):
            ref = g.reduce(r.join(values[word], g.step(0, x)))
            self.given.append(ref)
        # Check the abelian displacement on each supplied path.
        disp = {0: (0, 0)}
        for node in r.ancestors(self.given):
            u, v, letter = r.nodes[node]
            if u:
                disp[node] = tuple((i + j) % d for i, j in zip(disp[u], disp[v]))
            else:
                axis, e = letter
                disp[node] = (e, 0) if axis == 0 else (0, e)
        for node, (x, y, _, _) in zip(self.given, self.rect):
            check(disp[node] == (x % d, y % d), "wrong endpoint residues")

        self.loops = {}
        for idx, z in enumerate(board.holes, 1):
            access = self.given[idx]
            circuit = self.perimeter(_contour(z))
            result = (
                g.reduce(r.combine((access, circuit, g.inverse(access))))
                if circuit
                else 0
            )
            self.loops[z[:2]] = result
        self.order = sorted(self.loops, key=lambda z: (z[0], -z[1]))
        wall = _contour(board.wall)
        check(g.equal(self.based(wall), self.perimeter(wall)), "wrong outer word")
        # Each hole contour is already consistent because it contains
        # only its own mark. Check contacts between perimeter systems.
        self.known = {}
        for i, j in combinations(range(len(self.rect)), 2):
            for p in set(_contacts(self.rect[i], self.rect[j])):
                check(
                    g.equal(self.at(i, p), self.at(j, p)), "inconsistent shared vertex"
                )

    def perimeter(self, path):
        return self.g.reduce(
            self.r.combine(
                self.g.step(0, i - x) if y == j else self.g.step(1, j - y)
                for (x, y), (i, j) in pairwise(path)
            )
        )

    def based(self, path):
        terms = []
        for (x, y), (i, j) in pairwise(path):
            check(i == x or y == j, "nonrectilinear step")
            if i == x:
                continue
            lo, hi = sorted((x, i))
            w = self.r.combine(
                self.loops[u, v] for u, v in self.order if lo <= u < hi and v < y
            )
            terms.append(w if x < i else self.g.inverse(w))
        return self.g.reduce(self.r.combine(terms))

    def at(self, i, p):
        if (i, p) not in self.known:
            path = _route(self.rect[i], p)
            check(path is not None)
            self.known[i, p] = self.g.reduce(
                self.r.combine(
                    (
                        self.g.inverse(self.based(path)),
                        self.given[i],
                        self.perimeter(path),
                    )
                )
            )
        return self.known[i, p]

    def access(self, p):
        for i, z in enumerate(self.rect):
            if _route(z, p) is not None:
                return self.at(i, p)
        raise ValueError("query endpoint outside the prescribed perimeters")

    def query(self, path):
        """Return a node for the reduced word. Runs are given by endpoints."""
        check(type(path) in (tuple, list) and path)
        for p in path:
            check(type(p) in (tuple, list) and len(p) == 2)
            x, y = p
            check(type(x) is int and type(y) is int)
            check(0 <= x <= self.board.wall[2] and 0 <= y <= self.board.wall[3])
        start = self.access(tuple(path[0]))
        end = self.access(tuple(path[-1]))
        return self.g.reduce(
            self.r.combine((self.g.inverse(start), self.based(path), end))
        )


def dumps(board, records):
    """Write two ordered pairs (copy phrases, access spans) as one bit string."""
    digits = []

    def emit(x):
        check(type(x) is int and 0 <= x <= board.limit)
        digits.append(format(x, "0" + str(board.width) + "b"))

    check(len(records) == 2)
    for d, (phrases, spans) in zip((board.a, board.b), records):
        check(len(phrases) <= board.cap(d) and len(spans) == len(board.holes))
        emit(len(phrases))
        for length, source, atom in phrases:
            if source is None:
                check(length == 1)
                color, u = atom
                check(0 <= color < d and 0 <= u < d)
                for x in (0, color, u):
                    emit(x)
            else:
                check(length > 0 and atom is None)
                for x in (length, source, 0):
                    emit(x)
        for span in spans:
            check(len(span) == 4)
            for x in span:
                emit(x)
    return "".join(digits)


def loads(board, bits):
    """Check the records and return both group systems."""
    w = board.width
    check(type(bits) is str and len(bits) % w == 0)
    words = len(bits) // w
    check(
        words
        <= 2 + 8 * len(board.holes) + 3 * (board.cap(board.a) + board.cap(board.b))
    )
    check(not set(bits) - {"0", "1"})
    cursor = 0

    def take():
        nonlocal cursor
        check(cursor + w <= len(bits), "truncated record")
        cursor += w
        x = int(bits[cursor - w : cursor], 2)
        check(x <= board.limit)
        return x

    out = []
    for d in (board.a, board.b):
        count = take()
        check(
            count <= board.cap(d)
            and (3 * count + 4 * len(board.holes)) * w <= len(bits) - cursor
        )
        phrases = []
        for _ in range(count):
            k, x, y = take(), take(), take()
            if k:
                check(y == 0)
                phrases.append((k, x, None))
            else:
                check(x < d and y < d)
                phrases.append((1, None, (x, y)))
        spans = [tuple(take() for _ in range(4)) for _ in board.holes]
        out.append(System(board, d, phrases, spans))
    check(cursor == len(bits), "surplus data")
    return tuple(out)


class Projection:
    """One reduced list. Axis 1 scans a column upwards, axis 0 a row to the right."""

    def __init__(self, system, axis, index, start, end):
        board = system.board
        check(all(type(x) is int for x in (axis, index, start, end)))
        check(axis in (0, 1))
        cross = 1 - axis
        check(
            0 <= index < board.wall[cross + 2]
            and 0 <= start < end <= board.wall[axis + 2]
        )
        before = start == 0
        after = end == board.wall[axis + 2]
        for z in board.holes:
            if z[cross] <= index < z[cross] + z[cross + 2]:
                lo, hi = z[axis], z[axis] + z[axis + 2]
                check(hi <= start or lo >= end, "interval meets a vacancy")
                before |= start == hi
                after |= end == lo
        check(before and after, "expected maximal occupied interval")
        path = (
            ((index, start), (index, end)) if axis else ((start, index), (end, index))
        )
        self.node = system.query(path)
        self.r = r = system.r
        self.d = d = system.d
        self.index = index
        h = board.a * board.b // d
        inv = pow(h, -1, d)
        self.mass = mass = {0: 0}
        self.offset = delta = {0: 0}
        for n in r.ancestors((self.node,)):
            a, b, atom = r.nodes[n]
            if a:
                mass[n] = mass[a] + mass[b]
                delta[n] = (delta[a] + delta[b]) % d
            elif atom[0] == axis:
                mass[n] = (atom[1] * inv) % d
                delta[n] = 0
            else:
                mass[n] = 0
                delta[n] = atom[1]
        self.count = mass[self.node]
        check(
            delta[self.node] == 0 and h * self.count <= end - start,
            "incompatible line word",
        )

    def phase(self, rank):
        """Return phase number rank, indexed from zero."""
        check(type(rank) is int and 0 <= rank < self.count)
        x = self.node
        phase = self.index
        while self.r.length[x] > 1:
            a, b, _ = self.r.nodes[x]
            if rank < self.mass[a]:
                x = a
            else:
                phase += self.offset[a]
                rank -= self.mass[a]
                x = b
        return phase % self.d
