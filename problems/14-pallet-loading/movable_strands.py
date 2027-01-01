"""Normalize and recover the abscissas of moving rectangular vacancies.

An instance z is already normalized, with 1 <= a <= b and gcd(a,b)=1.
A Spec fixes both dimensions and optionally either lower coordinate.
Coordinates of vacancies in an input layout follow the order of specs.
The output layout lists them in geometric order. The associations are
available from the recovered short records.

The horizontal header contains three orders and small period differences.
No absolute numerical coordinate is required in the header.
"""

from __future__ import annotations

from bisect import bisect_right
from itertools import pairwise
from math import gcd
from typing import NamedTuple

from phase_strands import Layout, check_layout
from waste_kernel import Grid, Instance


class Spec(NamedTuple):
    width: int
    height: int
    x: int | None = None
    y: int | None = None


def _require(ok, reason="inconsistent horizontal data"):
    if not ok:
        raise ValueError(reason)


def _input(z, specs):
    _require(
        type(z) is Instance
        and all(type(q) is int for q in z)
        and min(z[:4]) > 0
        and z.n >= 0
        and z.a <= z.b
        and gcd(z.a, z.b) == 1
    )
    _require(type(specs) in (list, tuple), "expected vacancy specifications")
    for h in specs:
        _require(
            type(h) is Spec
            and type(h.width) is int
            and type(h.height) is int
            and 1 <= h.width <= z.W
            and 1 <= h.height <= z.H
        )
        for c, d, m in ((h.x, h.width, z.W), (h.y, h.height, z.H)):
            _require(c is None or (type(c) is int and 0 <= c <= m - d))
    _require(sum(h.width * h.height for h in specs) == z.waste, "wrong waste")


class _Differences:
    """Inequalities x[j] - x[i] >= c. Vertex 0 is the zero reference."""

    def __init__(self, n):
        self.n = n
        self.edges = []

    def lower(self, i, j, c):
        self.edges.append((i, j, c))

    def equal(self, i, j, c):
        self.lower(i, j, c)
        self.lower(j, i, -c)

    def solve(self):
        v = [0] * self.n
        for _ in range(self.n):
            improved = False
            for i, j, c in self.edges:
                if v[j] < v[i] + c:
                    v[j] = v[i] + c
                    improved = True
            if not improved:
                return tuple(x - v[0] for x in v)
        raise ValueError("inconsistent difference bounds")


def _order(vals):
    rank = {v: i for i, v in enumerate(sorted(set(vals)))}
    return tuple(rank[v] for v in vals)


def _pins(z, specs):
    yield 0, 0
    yield 1, z.W
    for k, h in enumerate(specs):
        if h.x is not None:
            yield 2 * k + 2, h.x
            yield 2 * k + 3, h.x + h.width


def _indices(z, specs, rank, d, m):
    _require(tuple(rank) == _order(rank), "rank gap")
    inv = pow(d, -1, m)
    diff = _Differences(len(rank))
    for i in range(len(rank)):
        diff.lower(0, i, 0)
        diff.lower(i, 0, 1 - m)
    for i, x in _pins(z, specs):
        diff.equal(0, i, x * inv % m)
    ids = sorted(range(len(rank)), key=rank.__getitem__)
    for i, j in pairwise(ids):
        if rank[i] == rank[j]:
            diff.equal(i, j, 0)
        else:
            diff.lower(i, j, 1)
    for k, h in enumerate(specs):
        i = 2 * k + 2
        delta = h.width * inv % m
        if rank[i + 1] < rank[i]:
            delta -= m
        diff.equal(i, i + 1, delta)
    return diff.solve()


def _events(z, specs, I, J, ranks, clips, cap):
    """Solve ordinary quotient differences after the index deformation."""
    _require(tuple(ranks) == _order(ranks) and ranks[0] == 0 and ranks[1] == max(ranks))
    n = max(ranks) + 1
    _require(n == len(clips) + 1 and all(0 <= u <= cap for u in clips))
    p = z.a * z.b
    residues = [None] * n
    for c, i, j in zip(ranks, I, J):
        u = (z.a * i + z.b * j) % p
        _require(residues[c] in (None, u), "unequal residues at tied events")
        residues[c] = u
    diff = _Differences(n)
    for i, x in _pins(z, specs):
        q, r = divmod(x, p)
        _require(residues[ranks[i]] == r)
        diff.equal(0, ranks[i], q)
    for i, u in enumerate(clips):
        diff.lower(i, i + 1, int(residues[i] >= residues[i + 1]))
        if u == cap:
            diff.lower(i, i + 1, u)
        else:
            diff.equal(i, i + 1, u)
    for k, h in enumerate(specs):
        i, j = ranks[2 * k + 2 : 2 * k + 4]
        q, r = divmod(h.width + residues[i] - residues[j], p)
        _require(i < j and r == 0)
        diff.equal(i, j, q)
    quotients = diff.solve()
    return tuple(residues[i] + p * quotients[i] for i in ranks)


def _transfers(z, layout):
    """Inspect grid faces. Inside a grid, aligned ends and starts cancel."""
    changes = set()
    starts = {}
    for x, y, w, h, c, r in layout.grids:
        for side in (x, x + w * c):
            starts.setdefault(side, []).append(
                (y, y + h * r, r if h == z.a else 0, int(side == x))
            )
    for x, y, w, h in layout.vacancies:
        for side in (x, x + w):
            starts.setdefault(side, []).append((y, y + h, None, 0))
    total = 0
    for cut, faces in starts.items():
        if not 0 < cut < z.W:
            continue
        walls = [
            (y, y + h * r)
            for x, y, w, h, c, r in layout.grids
            if x < cut < x + w * c and (cut - x) % w
        ]
        walls.extend((y, y + h) for x, y, w, h in layout.vacancies if x < cut < x + w)
        bounds = sorted(v for y, v in walls)
        counts = {}
        for y, _, rows, enter in faces:
            k = bisect_right(bounds, y)
            if rows is None or counts.get(k, 0) is None:
                counts[k] = None
            else:
                counts[k] = counts.get(k, 0) + (rows if enter else -rows)
        cost = sum(bool(n) for n in counts.values())
        if cost:
            total += cost
            changes.add(cut)
    return total, sorted(changes)


def _stretch(old, new):
    f = dict(zip(old, new))
    xs = sorted(f)

    def lookup(i):
        return f[xs[bisect_right(xs, i) - 1]]

    return lookup


def _deform(z, specs, layout, xs):
    a, b = z.a, z.b
    ia, ib = pow(a, -1, b), pow(b, -1, a)
    i0 = tuple(x * ia % b for x in xs)
    j0 = tuple(x * ib % a for x in xs)
    ri, rj = _order(i0), _order(j0)
    f = _stretch(i0, _indices(z, specs, ri, a, b))
    g = _stretch(j0, _indices(z, specs, rj, b, a))

    def image(x):
        i, j = x * ia % b, x * ib % a
        # Leave the signed carry (x-a*i-b*j)/p untouched.
        return x + a * (f(i) - i) + b * (g(j) - j)

    grids = []
    for x, y, w, h, c, r in layout.grids:
        nx = image(x)
        nc, rem = divmod(image(x + w * c) - nx, w)
        _require(not rem and nc >= 0)
        if nc:
            grids.append(Grid(nx, y, w, h, nc, r))
    holes = tuple((image(x), y, w, h) for x, y, w, h in layout.vacancies)
    result = Layout(tuple(grids), holes)
    _require(check_layout(z, result), "invalid horizontal deformation")
    return result, tuple(map(image, xs)), ri, rj


def _gamma(v):
    s = bin(v + 1)[2:]
    return "0" * (len(s) - 1) + s


def _fixed(vals, bound):
    return "".join(f"{v:0{bound.bit_length()}b}" for v in vals)


def _cap(t, e):
    # More than 2+15t+6e, an upper bound for the number of extracted groups.
    return 16 * (1 + t + e) + 1


def encode(z, specs, layout):
    """Build a movable word from an integral layout in normalized units.

    The multiplicity encoder in short_strands may search. That operation is
    never part of decoding. The output need not retain a movable position.
    """
    from short_strands import extract

    _input(z, specs)
    _require(check_layout(z, layout) and len(layout.vacancies) == len(specs))
    labels = [0, z.W]
    for h, (x, y, w, v) in zip(specs, layout.vacancies):
        _require((h.width, h.height) == (w, v) and h.x in (None, x) and h.y in (None, y))
        labels.extend((x, x + w))
    e, marks = _transfers(z, layout)
    labels.extend(marks)
    small, after, ri, rj = _deform(z, specs, layout, labels)
    cost, now = _transfers(z, small)
    _require(cost <= e and set(now) <= set(after), "missing transfer label")
    free = {k for k, h in enumerate(specs) if h.y is None}
    times = sorted(set(after) - {0, z.W})
    events, _, payload = extract(z, small, free_y=free, events=times)
    _require(list(events) == times, "additional event")
    cap = _cap(len(specs), e)
    p = z.a * z.b
    quotients = [x // p for x in sorted(set(after))]
    clips = tuple(min(r - l, cap) for l, r in pairwise(quotients))
    order = _order(after)
    word = (
        _gamma(e)
        + _gamma(len(marks))
        + _fixed((*ri, *rj, *order), len(labels) - 1)
        + _fixed(clips, cap)
        + payload
    )
    read(z, specs, word, max_edits=e)
    return word


def _unpack(z, specs, word, max_edits):
    from short_strands import Hole

    _input(z, specs)
    _require(type(word) is str and word and not set(word) - {"0", "1"}, "expected bits")
    _require(max_edits is None or (type(max_edits) is int and max_edits >= 0))
    pos = 0

    def integer():
        nonlocal pos
        j = word.find("1", pos)
        _require(j >= 0, "incomplete code")
        pos = 2 * j - pos + 1
        _require(pos <= len(word), "incomplete code")
        return int(word[j:pos], 2) - 1

    def fixed(size, bound):
        nonlocal pos
        n = bound.bit_length()
        start = pos
        pos += size * n
        _require(pos <= len(word), "truncated order")
        return tuple(int(word[i : i + n], 2) for i in range(start, pos, n))

    e, r = integer(), integer()
    _require(
        r <= e <= 2 * z.n // z.b and (max_edits is None or e <= max_edits), "transfer budget"
    )
    count = 2 + 2 * len(specs) + r
    ri, rj, order = (fixed(count, count - 1) for _ in range(3))
    I = _indices(z, specs, ri, z.a, z.b)
    J = _indices(z, specs, rj, z.b, z.a)
    cap = _cap(len(specs), e)
    clips = fixed(max(order), cap)
    after = _events(z, specs, I, J, order, clips, cap)
    holes = tuple(
        Hole(after[2 * k + 2], after[2 * k + 3], h.height, h.y) for k, h in enumerate(specs)
    )
    times = tuple(sorted(set(after) - {0, z.W}))
    return times, holes, word[pos:], e


def read(z, specs, word, *, max_edits=None):
    """Recover a physical layout. The work is polynomial in the supplied bits."""
    from short_strands import read as complete

    times, holes, payload, e = _unpack(z, specs, word, max_edits)
    result = complete(z, times, holes, payload, max_edits=e)
    _require(_transfers(z, result)[0] <= e, "too many physical transfers")
    return result


def verify(z, specs, word, *, max_edits=None):
    try:
        read(z, specs, word, max_edits=max_edits)
        return True
    except ValueError:
        return False


def read_pallet(A, B, a, b, n, word, *, max_edits=None):
    """Use one movable square per unit of normalized waste, then scale back.

    The bound can be exponential in the binary input length. Guard the
    number of vacancy descriptors by the actual word length before allocating.
    """
    from waste_kernel import check_grids, normalize

    z = normalize(A, B, a, b, n)
    _require(type(word) is str and 0 <= z.waste <= len(word), "too few vacancy bits")
    result = read(z, (Spec(1, 1),) * z.waste, word, max_edits=max_edits)
    d = gcd(a, b)
    out = tuple(Grid(x * d, y * d, u * d, v * d, c, r) for x, y, u, v, c, r in result.grids)
    _require(check_grids(Instance(A, B, a, b, n), out), "invalid lift")
    return out


def verify_pallet(A, B, a, b, n, word, *, max_edits=None):
    """Check an existential packing witness for the original five integers."""
    try:
        read_pallet(A, B, a, b, n, word, max_edits=max_edits)
        return True
    except ValueError:
        return False
