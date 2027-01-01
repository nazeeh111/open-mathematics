"""Short fixed-endpoint certificates for coprime rectangular pallet loading.

All quantities use normalized units. Multiplicities are recovered from the
short word. Its size depends on hole, edit and supplied event counts, with
no dependence on the magnitudes of dimensions.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, pairwise
from math import gcd, lcm
from typing import NamedTuple

from waste_kernel import Instance

import phase_strands as ps
from phase_strands import Band, Layout


class Hole(NamedTuple):
    """A stationary rectangle [left,right) with prescribed height and optional bottom."""

    left: int
    right: int
    height: int
    y: int | None = None


class Group(NamedTuple):
    """Start and stop are ranks among the distinct event coordinates."""

    kind: str
    start: int
    stop: int
    rank: int


class Edit(NamedTuple):
    """Each face lists A and B opening ranks followed by A and B closing ranks."""

    old: tuple[int, int, int, int]
    new: tuple[int, int, int, int]


class Shape(NamedTuple):
    groups: tuple[Group, ...]
    ranks: tuple[tuple[int, int], ...]  # one pair per hole
    batches: tuple[tuple[Edit, ...], ...]  # one batch per interior event


class Record(NamedTuple):
    shape: Shape
    lifts: tuple[tuple[int, int], ...]  # short signed lifts of row sums
    pivots: tuple[int, ...]  # independent column indices
    other: tuple[int, ...]  # whole periods outside the pivots


class _Input(NamedTuple):
    z: Instance
    times: tuple[int, ...]
    holes: tuple[Hole, ...]
    extra: int


class _System(NamedTuple):
    words: tuple
    rows: tuple
    rhs: tuple
    pins: tuple
    edits: int


def _need(test, why):
    if not test:
        raise ValueError(why)


def _seq(items):
    return type(items) in (tuple, list)


def _nat(v):
    return type(v) is int and v >= 0


def _input(z, events, holes):
    _need(
        type(z) is Instance
        and all(_nat(x) for x in z)
        and min(z.W, z.H, z.a) > 0
        and z.a <= z.b
        and gcd(z.a, z.b) == 1,
        "expected normalized Instance with sorted coprime tile sides",
    )
    _need(
        _seq(events) and all(_nat(x) and x <= z.W for x in events),
        "invalid coordinates",
    )
    _need(_seq(holes), "invalid hole sequence")
    automatic = {0, z.W}
    area = 0
    for h in holes:
        _need(
            type(h) is Hole
            and all(_nat(x) for x in h[:3])
            and h.left < h.right <= z.W
            and 0 < h.height <= z.H
            and (h.y is None or (_nat(h.y) and h.y + h.height <= z.H)),
            "invalid hole",
        )
        automatic.update((h.left, h.right))
        area += (h.right - h.left) * h.height
    _need(area == z.waste, "hole area disagrees with tile count")
    times = tuple(sorted(automatic.union(events)))
    return _Input(z, times, tuple(holes), len(times) - len(automatic))


def _limit(t, e, extra):
    g = 2 + 14 * t + 6 * e
    s = 2 * t + extra
    d = 2 * t + e
    r = 2 + d + t
    q = max(g + t, s + 1, d).bit_length()
    return g, s, d, r, q


def bit_bound(t, e=0, extra=None):
    """Bound with t holes, e unmarked edits and extra distinct interior x values.

    Extra counts locations other than hole sides, including transfer locations.
    By default extra=e, which covers all unmarked edits.
    """
    if extra is None:
        extra = e
    _need(all(_nat(v) for v in (t, e, extra)), "negative parameter")
    g, s, d, r, q = _limit(t, e, extra)
    return (
        2 * (e + 1).bit_length()
        + 2 * (g + 1).bit_length()
        + g * (1 + 3 * q)
        + 2 * t * q
        + s * q
        + 8 * d * q
        + 2 * r * (2 * g).bit_length()
        + 2 * g
        + 4 * r * (g + r + 1).bit_length()
    )


def _gamma(v):
    _need(_nat(v), "nonnegative value required")
    digits = bin(v + 1)[2:]
    return "0" * (len(digits) - 1) + digits


def _fixed(v, k):
    _need(_nat(v) and v.bit_length() <= k, "field overflow")
    return f"{v:0{k}b}"


class _Stream:
    def __init__(self, bits):
        _need(
            type(bits) is str and bits and not set(bits) - {"0", "1"},
            "binary text required",
        )
        self.bits = bits
        self.i = 0

    def get(self, k):
        j = self.i
        self.i += k
        _need(self.i <= len(self.bits), "truncated field")
        return int(self.bits[j : self.i], 2)

    def gamma(self, maxzeros):
        end = self.bits.find("1", self.i)
        zeros = end - self.i
        _need(0 <= zeros <= maxzeros, "invalid or oversized gamma code")
        self.i = end
        return self.get(zeros + 1) - 1, zeros


def header(bits):
    """Read (unmarked edits, tile groups) only. This does not verify a record."""
    stream = _Stream(bits)
    e, _ = stream.gamma(len(bits).bit_length())
    g, _ = stream.gamma(len(bits).bit_length())
    _need(max(e, g) <= len(bits), "oversized header")
    return e, g


def _orders(I, shape):
    z, times, holes, _ = I
    G, T = len(shape.groups), len(holes)
    _need(len(shape.ranks) == T and len(shape.batches) == len(times) - 2, "record lengths")
    index = {x: i for i, x in enumerate(times)}
    for g in shape.groups:
        _need(
            type(g) is Group
            and g.kind in ("A", "B")
            and all(_nat(v) for v in g[1:])
            and g.start < g.stop < len(times),
            "invalid group",
        )
        w = z.b if g.kind == "A" else z.a
        _need((times[g.stop] - times[g.start]) % w == 0, "fractional tile lifetime")
    born = [g.start for g in shape.groups] + [index[h.left] for h in holes]
    died = [g.stop for g in shape.groups] + [index[h.right] for h in holes]
    own = [int(g.kind == "B") for g in shape.groups]
    words = []
    for k in range(len(times) - 1):
        pair = []
        for j in (0, 1):
            old = [i for i in words[-1][j] if died[i] > k] if words else []
            fresh = [i for i in range(G + T) if born[i] == k and (i >= G or own[i] == j)]
            slots = [None] * (len(old) + len(fresh))
            for i in fresh:
                p = shape.groups[i].rank if i < G else shape.ranks[i - G][j]
                _need(_nat(p) and p < len(slots) and slots[p] is None, "insertion rank")
                slots[p] = i
            stream = iter(old)
            pair.append(tuple(next(stream) if i is None else i for i in slots))
        _need(
            tuple(i for i in pair[0] if i >= G) == tuple(i for i in pair[1] if i >= G),
            "marker order differs between projections",
        )
        words.append(tuple(pair))
    return tuple(words), born, died


def _system(I, shape):
    """Build the two wall, edit and fixed-marker prefix rows."""
    z, _, holes, _ = I
    G = len(shape.groups)
    words, born, died = _orders(I, shape)
    rows, rhs, pins = [], [], []

    def gap(part):
        first = tuple(i for i in part[0] if i >= G)
        _need(first == tuple(i for i in part[1] if i >= G), "marker mismatch at cut")
        return sum(holes[i - G].height for i in first)

    def row(old, new, c):
        coeff = [0] * G
        for pair, s in ((old, -1), (new, 1)):
            for seq in pair:
                for i in seq:
                    if i < G:
                        coeff[i] += s
        rows.append(tuple(coeff))
        rhs.append(c)

    row((), words[0], z.H - gap(words[0]))
    row(words[-1], (), gap(words[-1]) - z.H)
    unmarked = 0
    for k, batch in enumerate(shape.batches, 1):
        prev, current = words[k - 1 : k + 1]
        pos = [(0, 0), (0, 0)]
        for edit in batch:
            delta = []
            for side, (face, seq) in enumerate(zip(edit, (prev, current))):
                _need(len(face) == 4 and all(_nat(v) for v in face), "invalid gap")
                for j in (0, 1):
                    _need(
                        pos[side][j] <= face[j] <= face[j + 2] <= len(seq[j]),
                        "unordered edit",
                    )
                piece = tuple(seq[j][face[j] : face[j + 2]] for j in (0, 1))
                _need(
                    any(piece)
                    and all((born if side else died)[i] == k for part in piece for i in part),
                    "empty gap or surviving member",
                )
                delta.append(piece)
            for j in (0, 1):
                _need(
                    prev[j][pos[0][j] : edit.old[j]] == current[j][pos[1][j] : edit.new[j]],
                    "different clean subwords",
                )
            old, new = map(gap, delta)
            unmarked += int(old == new == 0)
            row(delta[0], delta[1], old - new)
            pos = [edit.old[2:], edit.new[2:]]
        for j in (0, 1):
            _need(
                prev[j][pos[0][j] :] == current[j][pos[1][j] :],
                "different clean suffixes",
            )
    for j, h in enumerate(holes):
        if h.y is None:
            continue
        k = born[G + j]
        ranks = shape.ranks[j]
        before = tuple(words[k][s][: ranks[s]] for s in (0, 1))
        pins.append((k, ranks))
        row((), before, h.y - gap(before))
    _need(G <= 2 + 14 * len(holes) + 6 * unmarked, "too many groups")
    return _System(words, tuple(rows), tuple(rhs), tuple(pins), unmarked)


def _decode(I, bits, max_edits):
    stream = _Stream(bits)
    _need(max_edits is None or _nat(max_edits), "invalid edit budget")
    t = len(I.holes)
    e, _ = stream.gamma(len(bits).bit_length())
    _need(e <= len(bits) and (max_edits is None or e <= max_edits), "excess edit budget")
    Gmax, _, D, _, q = _limit(t, e, I.extra)
    _need(len(bits) <= bit_bound(t, e, I.extra), "too many bits")
    G, _ = stream.gamma(Gmax.bit_length())
    _need(G <= Gmax and G <= len(bits), "invalid group count")

    def field():
        return stream.get(q)

    groups = tuple(Group("AB"[stream.get(1)], field(), field(), field()) for _ in range(G))
    ranks = tuple((field(), field()) for _ in I.holes)
    batches = []
    for _ in range(len(I.times) - 2):
        d = field()
        _need(d <= D, "too many edited pieces")
        D -= d
        batches.append(
            tuple(
                Edit(tuple(field() for _ in range(4)), tuple(field() for _ in range(4)))
                for _ in range(d)
            )
        )
    shape = Shape(groups, ranks, tuple(batches))
    M = _system(I, shape)
    _need(M.edits == e, "unmarked edit count")
    r = len(M.rhs)
    k = max(1, (2 * G).bit_length())
    lifts = tuple((stream.get(k) - G, stream.get(k) - G) for _ in range(r))
    _need(all(abs(x) <= G for p in lifts for x in p), "oversized lift")
    pivots = tuple(i for i in range(G) if stream.get(1))
    remaining = 2 * r * (r + G + 1).bit_length()
    other = []
    for _ in range(G - len(pivots)):
        v, d = stream.gamma(remaining)
        remaining -= d
        other.append(v)
    _need(stream.i == len(bits), "trailing data")
    return Record(shape, lifts, pivots, tuple(other)), M


def _encode(I, rec, M):
    G = len(rec.shape.groups)
    e = M.edits
    q = _limit(len(I.holes), e, I.extra)[-1]

    def field(x):
        return _fixed(x, q)

    values = [_gamma(e), _gamma(G)]
    for g in rec.shape.groups:
        values.extend((str(int(g.kind == "B")), field(g.start), field(g.stop), field(g.rank)))
    for p in rec.shape.ranks:
        values.extend(map(field, p))
    for batch in rec.shape.batches:
        values.append(field(len(batch)))
        for edit in batch:
            values.extend(map(field, edit.old + edit.new))
    for p in rec.lifts:
        values.extend(_fixed(x + G, max(1, (2 * G).bit_length())) for x in p)
    mask = set(rec.pivots)
    values.extend(str(int(i in mask)) for i in range(G))
    values.extend(_gamma(x) for x in rec.other)
    return "".join(values)


class _Potentials:
    """Integer differences x[j] >= x[i] + c. Vertex 0 is the common origin."""

    def __init__(self):
        self.n = 1
        self.edges = []

    def new(self):
        self.n += 1
        return self.n - 1

    def equal(self, i, j, c):
        self.edges.extend(((i, j, c), (j, i, -c)))

    def solve(self):
        d = [0] * self.n
        for _ in range(self.n):
            changed = False
            for i, j, c in self.edges:
                if d[j] < d[i] + c:
                    d[j] = d[i] + c
                    changed = True
            if not changed:
                return d
        raise ValueError("inconsistent prefix differences")


def _sums(groups, row, rem):
    return tuple(
        sum(r * c for g, r, c in zip(groups, rem, row) if g.kind == kind) for kind in ("A", "B")
    )


def _remainders(z, rec, M):
    G = len(rec.shape.groups)
    F = _Potentials()
    slots = {}
    cuts = []
    for pair in M.words:
        layer = []
        for j, word in enumerate(pair):
            nodes = [0]
            for i in word:
                l, r = nodes[-1], F.new()
                nodes.append(r)
                if i >= G:
                    F.equal(l, r, 0)
                else:
                    slots.setdefault(i, (l, r))
                    F.edges.extend(((l, r, 1), (r, l, -(z.a if j else z.b))))
            layer.append(nodes)
        cuts.append(layer)

    sums, rhs = [], []
    for (u, v), c in zip(rec.lifts, M.rhs):
        A = c * pow(z.a, -1, z.b) % z.b + u * z.b
        B = c * pow(z.b, -1, z.a) % z.a + v * z.a
        value, res = divmod(c - z.a * A - z.b * B, z.a * z.b)
        _need(not res, "inconsistent period residue")
        sums.append((A, B))
        rhs.append(value)
    for j in (0, 1):
        F.equal(0, cuts[0][j][-1], sums[0][j])
        F.equal(0, cuts[-1][j][-1], -sums[1][j])
    idx = 2

    def join(k, left, right, shift, bound):
        # Match *all* clean cuts. A zero-length interval still has one.
        for j in (0, 1):
            for n in range(bound[j] - left[j] + 1):
                F.equal(cuts[k - 1][j][left[j] + n], cuts[k][j][right[j] + n], shift[j])

    for k, batch in enumerate(rec.shape.batches, 1):
        left = right = (0, 0)
        shift = [0, 0]
        for old, new in batch:
            join(k, left, right, shift, old)
            left, right = old[2:], new[2:]
            for j in (0, 1):
                shift[j] += sums[idx][j]
            idx += 1
        join(k, left, right, shift, tuple(map(len, M.words[k - 1])))
    for k, ranks in M.pins:
        for j in (0, 1):
            F.equal(0, cuts[k][j][ranks[j]], sums[idx][j])
        idx += 1
    _need(idx == len(sums), "missing row")
    d = F.solve()
    rem = tuple(d[slots[i][1]] - d[slots[i][0]] for i in range(G))
    for target, row in zip(sums, M.rows):
        _need(_sums(rec.shape.groups, row, rem) == target, "wrong recovered remainder")
    return rem, rhs


def _dot(row, v):
    return sum(c * q for c, q in zip(row, v))


def _linear(rows, rhs, pivots):
    """Unique rational solution on an independent subset of columns."""
    m, n = len(rows), len(pivots)
    _need(n <= m, "dependent columns")
    A = [[Fraction(row[j]) for j in pivots] + [Fraction(c)] for row, c in zip(rows, rhs)]
    for j in range(n):
        k = next((i for i in range(j, m) if A[i][j]), None)
        _need(k is not None, "dependent columns")
        A[j], A[k] = A[k], A[j]
        scale = A[j][j]
        A[j] = [q / scale for q in A[j]]
        for i in range(m):
            if i != j and A[i][j]:
                d = A[i][j]
                A[i] = [u - d * v for u, v in zip(A[i], A[j])]
    _need(not any(row[-1] for row in A[n:]), "inconsistent period equations")
    return tuple(row[-1] for row in A[:n])


def _periods(rows, rhs, pivots, other):
    G = len(rows[0])
    J = set(pivots)
    _need(
        len(other) + len(pivots) == G
        and sorted(J) == list(pivots)
        and all(_nat(i) and i < G for i in pivots)
        and all(map(_nat, other)),
        "invalid period data",
    )
    vals = iter(other)
    u = [0 if i in J else next(vals) for i in range(G)]
    targets = [c - _dot(row, u) for row, c in zip(rows, rhs)]
    for i, x in zip(pivots, _linear(rows, targets, pivots)):
        _need(x >= 0 and x.denominator == 1, "fractional or negative period count")
        u[i] = x.numerator
    _need(all(_dot(row, u) == c for row, c in zip(rows, rhs)), "incorrect period sums")
    return u


def _weights(I, rec, M):
    z = I.z
    groups = rec.shape.groups
    G = len(groups)
    rem, rhs = _remainders(z, rec, M)
    u = _periods(M.rows, rhs, rec.pivots, rec.other)
    heights = []
    bands = []
    for i, g in enumerate(groups):
        width, unit = (z.b, z.a) if g.kind == "A" else (z.a, z.b)
        _need(1 <= rem[i] <= width, "remainder range")
        count = rem[i] + width * u[i]
        heights.append(unit * count)
        word = M.words[g.start][g.kind == "B"]
        rank = g.rank if g.kind == "A" else sum(j < G for j in word[: g.rank])
        bands.append(Band(g.kind, I.times[g.start], I.times[g.stop], count, rank))
    _need(
        all(_dot(row, heights) == c for row, c in zip(M.rows, M.rhs)),
        "wrong total heights",
    )
    placed = {}
    for A, B in M.words:
        marker = 0
        for i in A:
            if i < G:
                continue
            y = marker + sum(
                heights[j] for word in (A, B) for j in word[: word.index(i)] if j < G
            )
            _need(y == placed.setdefault(i, y), "moving marker")
            marker += I.holes[i - G].height
        _need(marker + sum(heights[i] for i in A + B if i < G) == z.H, "incomplete column")
    for j, h in enumerate(I.holes):
        y = placed[G + j]
        _need(h.y in (None, y), "incorrect prescribed bottom")
        bands.append(Band("V", h.left, h.right, h.height, rec.shape.ranks[j][0], y))
    return tuple(bands)


def _hard(I, rec, M, bands):
    """Impose physical edit cuts and stationary relative order at locked seams."""
    G = len(rec.shape.groups)
    times = sorted({x for t in bands for x in (t.left, t.right)})
    indices = {x: i for i, x in enumerate(times)}
    for k, (A, B) in enumerate(M.words):
        x = I.times[k]
        if x not in indices:
            _need(not rec.shape.batches[k - 1], "edit at empty event")
            continue
        actual = indices[x]
        e = 2 * actual
        for j, b in enumerate(B):
            if b >= G:
                continue
            for v in B:
                if v >= G:
                    for end in (e, e + 1):
                        yield (end, v, b), j < B.index(v)
        if not k:
            continue
        old = M.words[k - 1]
        for edit in rec.shape.batches[k - 1]:
            for side, (face, pair) in enumerate(zip(edit, (old, (A, B)))):
                for p in (0, 2):
                    for ia, i in enumerate(pair[0]):
                        for jb, j in enumerate(pair[1]):
                            if j < G and (ia < face[p]) != (jb < face[p + 1]):
                                yield (e - 1 + side, i, j), jb < face[p + 1]
        for i in A:
            if i not in old[0]:
                continue
            for j in B:
                if (
                    j < G
                    and j in old[1]
                    and (i >= G or (x - bands[i].left) % I.z.b or (x - bands[j].left) % I.z.a)
                ):
                    yield (e - 1, i, j), (e, i, j)


def _realize(I, bits, max_edits):
    rec, M = _decode(I, bits, max_edits)
    bands = _weights(I, rec, M)
    result = ps.solve(I.z, bands, tuple(_hard(I, rec, M, bands)))
    return bands, result


def recover(z, events, holes, bits, *, max_edits=None):
    """Return weighted bands after checking the complete certificate.

    Use read() for the constrained layout. Re-solving the bands alone omits
    the hard edit cuts and need not preserve the transfer budget.
    """
    return _realize(_input(z, events, holes), bits, max_edits)[0]


def read(z, events, holes, bits, *, max_edits=None):
    """Return a physically verified normalized Layout, or raise ValueError."""
    return _realize(_input(z, events, holes), bits, max_edits)[1]


def verify(z, events, holes, bits, *, max_edits=None):
    """Return whether the short record gives a valid constrained packing."""
    try:
        read(z, events, holes, bits, max_edits=max_edits)
    except ValueError:
        return False
    return True


# Optional reference encoder. Verification never performs these searches.
def _independent(rows, u):
    """Greedy independent set, preferring large period counts."""
    pivots = {}
    for j in sorted(range(len(u)), key=lambda i: -u[i]):
        vec = [Fraction(row[j]) for row in rows]
        for k, (_, basis) in sorted(pivots.items()):
            if vec[k]:
                vec = [a - vec[k] * b for a, b in zip(vec, basis)]
        p = next((k for k, v in enumerate(vec) if v), None)
        if p is not None:
            pivots[p] = (j, [v / vec[p] for v in vec])
    return tuple(sorted(j for j, b in pivots.values()))


def _small_codes(n, cap):
    """Enumerate all n-tuples with sum floor(log2(u+1)) at most cap."""
    # Iterative depth-first search avoids recursion limits on long records.
    path = []
    left = cap
    v = 0
    while True:
        cost = (v + 1).bit_length() - 1
        if len(path) == n or cost > left:
            if len(path) == n:
                yield tuple(path)
            if not path:
                return
            prev = path.pop()
            left += (prev + 1).bit_length() - 1
            v = prev + 1
        else:
            path.append(v)
            left -= cost
            v = 0


def _short_periods(rows, rhs, periods):
    """Compress a feasible whole-period vector, possibly changing it.

    A bounded search is the last resort. It depends exponentially on the
    matrix dimensions alone and is never needed by the reader.
    """
    r, n = len(rows), len(periods)
    cap = 2 * r * (r + n + 1).bit_length()
    u = list(periods)
    _need(
        all(_nat(t) for t in u) and all(_dot(row, u) == c for row, c in zip(rows, rhs)),
        "bad encoder witness",
    )
    # Common groups have the same interval and pin incidence. Pooling them
    # immediately removes arbitrarily large duplicate-column counts.
    first = {}
    for j, col in enumerate(zip(*rows)):
        i = first.setdefault(col, j)
        if i != j:
            u[i] += u[j]
            u[j] = 0
    for _ in range(n + 1):
        J = _independent(rows, u)
        outside = [i for i in range(n) if i not in J]
        if sum((u[i] + 1).bit_length() - 1 for i in outside) <= cap:
            return J, tuple(u[i] for i in outside)
        # Move on a primitive circuit until a positive coordinate nearly
        # vanishes. For unit circuits this strictly shrinks the support.
        changed = False
        for j in sorted(outside, key=lambda j: -u[j]):
            if not u[j]:
                continue
            expr = _linear(rows, [row[j] for row in rows], J)
            mult = lcm(*(x.denominator for x in expr))
            d = [0] * n
            d[j] = mult
            for i, x in zip(J, expr):
                d[i] = -int(x * mult)
            k = min(u[i] // v for i, v in enumerate(d) if v > 0)
            if k:
                u = [v - k * w for v, w in zip(u, d)]
                changed = True
                break
        if not changed:
            break
    # Any smaller independent subset may be extended to a full basis.
    # The product bound applies to its still smaller complement.
    rank = len(_independent(rows, u))
    bases = [
        J
        for J in combinations(range(n), rank)
        if len(_independent(tuple(tuple(row[j] for j in J) for row in rows), [0] * rank))
        == rank
    ]
    for other in _small_codes(n - rank, cap):
        for J in bases:
            try:
                _periods(rows, rhs, J, other)
                return J, other
            except ValueError:
                continue
    raise ArithmeticError("period compression failed")


def _from_counts(I, shape, counts):
    M = _system(I, shape)
    z = I.z
    periods, rem = [], []
    for g, count in zip(shape.groups, counts):
        w = z.b if g.kind == "A" else z.a
        p, r = divmod(count - 1, w)
        periods.append(p)
        rem.append(r + 1)
    lifts, rhs = [], []
    for row, c in zip(M.rows, M.rhs):
        A, B = _sums(shape.groups, row, rem)
        lifts.append((A // z.b, B // z.a))
        value, res = divmod(c - z.a * A - z.b * B, z.a * z.b)
        _need(not res, "nonintegral encoder periods")
        rhs.append(value)
    J, other = _short_periods(M.rows, rhs, periods)
    rec = Record(shape, tuple(lifts), J, other)
    bits = _encode(I, rec, M)
    _realize(I, bits, M.edits)
    return bits


def _dirty(specs, old, new):
    """Actual edited gaps, in order, as old and new intervals of array IDs."""
    a = b = 0
    shared = set(old.ids).intersection(new.ids)
    for sep in [i for i in old.ids if i in shared] + [None]:
        i, j = a, b
        while a < len(old.ids) and old.ids[a] != sep:
            a += 1
        while b < len(new.ids) and new.ids[b] != sep:
            b += 1

        def summary(ids):
            counts = [0, 0]
            for p in ids:
                kind, count = specs[p][3:]
                if kind == 2:
                    return None
                counts[kind] += count
            return counts

        left = summary(old.ids[i:a])
        if left is None or left != summary(new.ids[j:b]):
            yield (i, a), (j, b)
        a += 1
        b += 1


def _trace(z, layout):
    """Trace extracted ranks without expanding any row or any unit column."""
    import extract_strands as es

    specs, layers = es._layers(z, es._split(layout))
    links, transfers = es._links(specs, layers)
    es._refine(layers, links)
    records, counts, edits = [], [], {}
    ranks = [None] * len(layout.vacancies)
    first_hole = len(specs) - len(ranks)
    live = {}
    prev_ranks = None
    for k, layer in enumerate(layers):
        # Each position before an array is represented by tile ranks and
        # the number of preceding markers. Include the final position.
        marker = 0
        positions = []
        cutrank = []
        now = {}
        for j in (0, 1):
            cuts = sorted(layer.cuts[j])
            cutrank.append({t: i for i, t in enumerate(cuts)})
            if k:
                for l, r, n in links[k - 1][j]:
                    for p in layers[k - 1].cuts[j]:
                        if l <= p < l + n:
                            now[j, r + p - l] = live[j, p]
        active_holes = []
        for i in [*layer.ids, None]:
            u, v = layer.prefix[i]
            # Only marker and edited boundaries are necessarily group cuts.
            positions.append((cutrank[0].get(u), cutrank[1].get(v), marker))
            if i is not None and specs[i][3] == 2:
                active_holes.append((u, v))
                if specs[i][0] == layer.left:
                    ranks[i - first_hole] = (
                        cutrank[0][u] + marker,
                        cutrank[1][v] + marker,
                    )
                marker += 1
        for j in (0, 1):
            cuts = sorted(layer.cuts[j])
            for i, (lo, hi) in enumerate(pairwise(cuts)):
                key = j, lo
                if key in now:
                    p = now[key]
                    _need(counts[p] == hi - lo, "inconsistent group")
                    records[p][2] = layer.end
                else:
                    now[key] = len(records)
                    rank = i + sum(x[j] <= lo for x in active_holes)
                    records.append(["AB"[j], layer.left, layer.end, rank])
                    counts.append(hi - lo)

        def face(table, interval):
            fields = []
            for i in interval:
                u, v, m = table[i]
                _need(u is not None and v is not None, "unrefined dirty endpoint")
                fields.extend((u + m, v + m))
            return tuple(fields)

        if k:
            batch = tuple(
                Edit(face(prev_ranks, left), face(positions, right))
                for left, right in _dirty(specs, layers[k - 1], layer)
            )
            if batch:
                edits[layer.left] = batch
        live = now
        prev_ranks = positions
    return records, counts, tuple(ranks), edits, transfers


def _from_layout(I, layout, add_events):
    _need(ps.check_layout(I.z, layout), "invalid normalized grid layout")
    rec, counts, ranks, edits, t = _trace(I.z, layout)
    extra = set(edits) - set(I.times)
    _need(add_events or not extra, "unlisted transfer coordinate")
    if extra:
        I = _input(I.z, tuple(set(I.times) | extra), I.holes)
    idx = {x: i for i, x in enumerate(I.times)}
    groups = tuple(Group(kind, idx[x], idx[y], p) for kind, x, y, p in rec)
    batches = tuple(edits.get(x, ()) for x in I.times[1:-1])
    shape = Shape(groups, ranks, batches)
    bits = _from_counts(I, shape, counts)
    _need(_decode(I, bits, None)[1].edits == t, "transfer disagreement")
    return I, bits


def extract(z, layout, *, free_y=False, events=()):
    """Build (interior events, holes, bits) from a normalized grid layout.

    Initial hole order is the input vacancy order. free_y=True omits all
    vertical pins. A set of indices omits only those pins. Extra supplied
    coordinates are retained, and true transfer coordinates are inserted.
    """
    _need(type(layout) is Layout and _seq(layout.vacancies), "expected Layout")
    _need(
        all(_seq(q) and len(q) == 4 and all(_nat(v) for v in q) for q in layout.vacancies),
        "invalid vacancy data",
    )
    if type(free_y) is bool:
        free = set(range(len(layout.vacancies))) if free_y else set()
    else:
        _need(
            type(free_y) in (set, frozenset, list, tuple)
            and all(_nat(j) and j < len(layout.vacancies) for j in free_y),
            "unknown free hole",
        )
        free = set(free_y)
    holes = tuple(
        Hole(x, x + w, h, None if i in free else y)
        for i, (x, y, w, h) in enumerate(layout.vacancies)
    )
    I, bits = _from_layout(_input(z, events, holes), layout, True)
    return I.times[1:-1], holes, bits


def encode(z, events, holes, bands):
    """Recompress weighted Band records. All transfer abscissae must be supplied.

    The reference encoder may change the segmentation, weights and geometry.
    To preserve an existing grid layout's transfer budget, use extract().
    """
    I = _input(z, events, holes)
    # A specified marker may fill an omitted band pin. Associate tied
    # unpinned bands in caller order after exact matches have priority.
    _need(_seq(bands) and all(type(r) is Band for r in bands), "expected Band sequence")
    ps._check(z, bands)
    selected = list(bands)
    remaining = [i for i, r in enumerate(bands) if r.kind == "V"]
    for h in holes:
        if h.y is None:
            continue
        found = next(
            (
                i
                for y in (h.y, None)
                for i in remaining
                if (bands[i].left, bands[i].right, bands[i].count, bands[i].y)
                == (h.left, h.right, h.height, y)
            ),
            None,
        )
        _need(found is not None, "no matching fixed vacancy")
        remaining.remove(found)
        selected[found] = bands[found]._replace(y=h.y)
    result = ps.solve(z, selected)
    available = list(result.vacancies)
    ordered = [None] * len(holes)
    for j, h in sorted(enumerate(holes), key=lambda p: p[1].y is None):
        pos = next(
            (
                k
                for k, (x, y, w, t) in enumerate(available)
                if x == h.left and x + w == h.right and h.height == t and h.y in (None, y)
            ),
            None,
        )
        _need(pos is not None, "missing vacancy")
        ordered[j] = available.pop(pos)
    _need(not available, "extra vacancy")
    return _from_layout(I, Layout(result.grids, tuple(ordered)), False)[1]
