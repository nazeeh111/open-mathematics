"""Certificates for heights with at most two fillings of binary pallet loading.

A has width b and height a. B has width a and height b. A column lists
tiles from bottom to top. Its A codes are their phases modulo b. Its B
codes are the bitwise complements of the phases modulo a. All coordinates
are absolute in the normalized kernel except inside the two-port reader.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from math import gcd

import waste_kernel as wk
from cell_solver import Formula, need
from criterion import Checks
from marked_lines import Bits


def side_counts(H, a, b):
    """Least nonnegative counts, even if no full column is possible."""
    need(2 <= a < b and gcd(a, b) == 1)
    u = H * pow(a, -1, b) % b
    v = H * pow(b, -1, a) % a
    need(H <= a * b + u * a + v * b, "height has more than two fillings")
    return u, v


def limits_core(W, H, a, b, n):
    """Guard on data bits, allowing additional byte padding at the end."""
    need(all(type(t) is int and t > 0 for t in (W, H, a, b, n)))
    side_counts(H, a, b)
    k = W * H - a * b * n
    need(
        k > 0 and b <= 6 * k and H <= W < wk.width_threshold(H, a, b, k),
        "unsupported kernel",
    )
    return (2 * k + 2) * W.bit_length(), 40 * (k + 1) * W.bit_length()


def rebase(row, a, b, amount):
    return tuple((t + amount) % b if t >= 0 else ~((~t + amount) % a) for t in row)


class Logic(Formula):
    """The comparison z_ij states that B_j precedes A_i."""

    def __init__(self):
        super().__init__()
        self.keys.add(0)
        self.ban((0, 0))

    def new(self):
        result = len(self.keys)
        self.keys.add(result)
        return result

    def force(self, key, value):
        self.ban((key, int(not value)))

    def agree(self, p, q):
        i, u = p
        j, v = q
        if p == q:
            return
        self.ban((i, u), (j, 1 - v))
        self.ban((i, 1 - u), (j, v))

    def solution(self):
        ordered = Formula()
        ordered.keys = sorted(self.keys)
        ordered.bans = sorted(self.bans, key=sorted)
        return ordered.solve()


def constrain(F, table, u, v, i, j):
    """The changed entries get implications in both spatial directions."""
    key = table[i, j]
    if i:
        F.ban((table[i - 1, j], 1), (key, 0))
    if i + 1 < u:
        F.ban((key, 1), (table[i + 1, j], 0))
    if j:
        F.ban((key, 1), (table[i, j - 1], 0))
    if j + 1 < v:
        F.ban((table[i, j + 1], 1), (key, 0))


def shuffle(lists, table, z):
    A, B = lists
    i = j = 0
    row = []
    while i < len(A) or j < len(B):
        if i == len(A) or (j < len(B) and z[table[i, j]]):
            row.append(~B[j])
            j += 1
        else:
            row.append(A[i])
            i += 1
    return tuple(row)


class Face:
    def __init__(self, owner, lists, table=None):
        self.lists = tuple(map(tuple, lists))
        self.owner = owner
        self.F = owner.F
        self.counts = u, v = tuple(map(len, self.lists))
        self.ranks = ([], [])
        if table is None:
            table = {(i, j): self.F.new() for i in range(u) for j in range(v)}
            for i, j in table:
                constrain(self.F, table, u, v, i, j)
        self.table = table

    def pin(self, i, j):
        """The first i As and first j Bs are exactly a prefix."""
        u, v = self.counts
        need(0 <= i <= u and 0 <= j <= v, "invalid split")
        if i and j < v:
            self.F.force(self.table[i - 1, j], False)
        if j and i < u:
            self.F.force(self.table[i, j - 1], True)

    def observed(self, x):
        """Pin each hole by the two ranks and verify the available height."""
        r = self.owner
        a, b = r.dims
        holes = r.holes.get(x, ())
        need(
            a * self.counts[0] + b * self.counts[1] + len(holes) == r.H,
            "height mismatch",
        )
        for k, phases in enumerate(self.lists):
            width = r.dims[1 - k]
            for phase in phases:
                l = x - (x - phase) % width
                need(0 <= l <= r.W - width, "tile outside kernel")
        if r.bits.write:
            need(self.lists == r.source.phases(x), "inconsistent source")
        for h, y in enumerate(holes):
            i, j = (r.bits.number(t) for t in r.source_ranks(x, y))
            self.pin(i, j)
            need(i * a + j * b + h == y, "bad vacancy rank")
            for row, t in zip(self.ranks, (i, j)):
                need(not row or row[-1] <= t)
                row.append(t)
        return self

    def threshold(self, k, i, level):
        """Literal saying that tile i of type k has at least level unlike predecessors."""
        if level <= 0:
            return 0, 1
        if level > self.counts[1 - k]:
            return 0, 0
        if k:
            return self.table[level - 1, i], 0
        return self.table[i, level - 1], 1

    def surplus(self):
        u, v = self.owner.base
        a, b = self.owner.dims
        need(self.counts in ((u + b, v), (u, v + a)))
        return int(self.counts[0] == u)

    def core(self, x, port):
        """Pin and remove one consecutive packet of height ab at a formal face."""
        a, b = self.owner.dims
        u, v = self.owner.base
        p, q = port
        need(0 <= p <= u and 0 <= q <= v)
        kind = self.surplus()
        off = port[kind]
        width = self.owner.dims[1 - kind]
        self.pin(p, q)
        self.pin(p + (0 if kind else b), q + (a if kind else 0))
        L = list(self.lists)
        need(L[kind][off : off + width] == (x % width,) * width, "packet cannot renew")
        L[kind] = L[kind][:off] + L[kind][off + width :]
        table = {
            (i, j): self.table[
                i + (b if not kind and i >= p else 0), j + (a if kind and j >= q else 0)
            ]
            for i in range(u)
            for j in range(v)
        }
        return Face(self.owner, L, table)

    def restored(self, x, port, kind):
        """Insert an outgoing surplus and return both the full and restricted faces."""
        u, v = self.counts
        p, q = port
        need(0 <= p <= u and 0 <= q <= v)
        width = self.owner.dims[1 - kind]
        off = port[kind]
        L = list(self.lists)
        L[kind] = L[kind][:off] + (x % width,) * width + L[kind][off:]
        full = Face(self.owner, L)
        return full, full.core(x, port)

    def row(self, z):
        return shuffle(self.lists, self.table, z)


class Conservative:
    """One comparison variable per eligible-cut interval, with a change journal."""

    def __init__(self, left, L, R):
        self.left = left
        self.L, self.R = L, R
        self.journal = defaultdict(list)
        owner = left.owner
        a, b = owner.dims
        F = owner.F
        table = left.table.copy()
        A, B = left.lists
        P = a * b
        inv = pow(b, -1, a)
        for i, j in table:
            phase = A[i] + b * ((B[j] - A[i]) * inv % a)
            first = L + 1 + (phase - L - 1) % P
            for x in range(first, R + 1, P):
                self.journal[x].append(((i, j), F.new()))
        for x in sorted(self.journal):
            block = self.journal[x]
            table.update(block)
            for (i, j), _ in block:
                constrain(F, table, len(A), len(B), i, j)
        self.right = Face(owner, left.lists, table)
        owner.stats["renewal comparisons"] += sum(map(len, self.journal.values()))

    def rows(self, z, first, last):
        """Both requested extremes are inclusive. A synthetic end can be omitted."""
        table = self.left.table.copy()
        for x in range(self.L, self.R + 1):
            if x in self.journal:
                table.update(self.journal[x])
            if first <= x <= last:
                yield x, shuffle(self.left.lists, table, z)


def bins(phases, residue):
    """The renewal counts before, between and after the continuing letters."""
    counts = [0]
    keep = []
    for i, p in enumerate(phases):
        if p == residue:
            counts[-1] += 1
        else:
            keep.append((i, p))
            counts.append(0)
    return keep, counts


def edit(owner, k, phases, x, charge):
    """A cut beside vacancies, described by the changed renewal bins."""
    bits = owner.bits
    width = owner.dims[1 - k]
    residue = x % width
    keep, counts = bins(phases, residue)
    changed = []
    if bits.write:
        actual, next_counts = bins(owner.source.phases(x)[k], residue)
        need([p for i, p in actual] == [p for i, p in keep])
        changed = [
            (i, y) for i, (v, y) in enumerate(zip(counts, next_counts)) if v != y
        ]
    number = bits.number(len(changed))
    need(number <= min(charge, len(counts)), "too many renewal bins")
    previous = -1
    for i in range(number):
        j, c = changed[i] if bits.write else (0, 0)
        j, c = bits.number(j), bits.number(c)
        need(previous < j < len(counts) and c != counts[j], "noncanonical bin")
        counts[j] = c
        previous = j
    need((sum(counts) + len(keep)) * owner.dims[k] <= owner.H, "projection too long")
    fresh = []
    mates = []
    for j, (i, p) in enumerate(keep):
        fresh.extend([residue] * counts[j])
        mates.append((i, len(fresh)))
        fresh.append(p)
    fresh.extend([residue] * counts[-1])
    owner.stats["changed bins"] += number
    return fresh, mates


def dirty(left, x):
    """A continuing tile has exactly the same lower ordinate on both faces."""
    r = left.owner
    c = len(r.holes.get(x - 1, ())) + len(r.holes.get(x, ()))
    need(c > 0)
    raw = []
    matches = []
    for k, phases in enumerate(left.lists):
        ph, links = edit(r, k, phases, x, c + r.H // r.P)
        raw.append(ph)
        matches.append(links)
    right = Face(r, raw).observed(x)
    for k, links in enumerate(matches):
        h, w = r.dims[k], r.dims[1 - k]
        for i, j in links:
            delta = (
                h * (i - j)
                + bisect_right(left.ranks[k], i)
                - bisect_right(right.ranks[k], j)
            )
            offset, rem = divmod(delta, w)
            need(
                not rem and -left.counts[1 - k] <= offset <= right.counts[1 - k],
                "continuing tile cannot keep its level",
            )
            for t in range(left.counts[1 - k] + 2):
                r.F.agree(left.threshold(k, i, t), right.threshold(k, j, t + offset))
            r.stats["matched continuers"] += 1
    r.stats["dirty cuts"] += 1
    return right


class Source:
    """Build the lists and the two formal openings from supplied kernel tiles."""

    def __init__(self, z, tiles):
        W, H, a, b, n = z
        need(isinstance(tiles, (tuple, list)) and len(tiles) == n, "source count")
        columns = [[] for _ in range(W)]
        for tile in tiles:
            need(
                isinstance(tile, (tuple, list))
                and len(tile) == 4
                and all(type(v) is int for v in tile),
                "invalid tile",
            )
            x, y, w, h = tile
            need(
                (w, h) in ((a, b), (b, a)) and 0 <= x <= W - w and 0 <= y <= H - h,
                "source bounds",
            )
            for i in range(x, x + w):
                columns[i].append((y, int(h == b), x % w))
        self.H = H
        self.dims = a, b
        self.vacancies = []
        self.starts = []
        self.words = []
        for x, col in enumerate(columns):
            starts = ([], [])
            seq = ([], [])
            p = 0
            for y, k, r in sorted(col):
                need(y >= p, "source overlap")
                self.vacancies.extend((x, t) for t in range(p, y))
                p = y + self.dims[k]
                starts[k].append(y)
                seq[k].append(r)
            self.vacancies.extend((x, t) for t in range(p, H))
            self.starts.append(starts)
            self.words.append(tuple(map(tuple, seq)))

    def phases(self, x):
        return self.words[x]

    def ranks(self, x, y):
        return tuple(bisect_left(v, y) for v in self.starts[x])

    def opening(self, x):
        left = x - 1
        ends = []
        for k in (0, 1):
            w = self.dims[1 - k]
            ends.extend(
                (y, self.dims[k])
                for y, p in zip(self.starts[left][k], self.words[left][k])
                if x % w != p
            )
        level = 0
        for y, h in sorted(ends) + [(self.H, 0)]:
            if self.ranks(left, y) != self.ranks(x, y):
                return x, *self.ranks(left, level)
            level = y + h
        raise ValueError("missing surplus change")

    def changes(self, L, R):
        return [
            x
            for x in range(L + 1, R + 1)
            if len(self.words[x - 1][0]) != len(self.words[x][0])
        ]


def impose(left, right, start, end, x, y):
    """Both restricted faces carry only core comparisons with a pinned opening."""
    r = left.owner
    a, b = r.dims
    need(left.lists == right.lists)
    if x == y:
        need(start == end)
        for key, value in left.table.items():
            r.F.agree((value, 1), (right.table[key], 1))
        return
    A, B = left.lists
    tests = Checks(
        a,
        b,
        tuple((t - x) % b for t in A),
        tuple((t - x) % a for t in B),
        start,
        end,
        y - x,
    )
    need(tests.ok, "infeasible duration")
    for t, i, j, value in tests.unary:
        r.F.force((left, right)[t].table[i, j], value)
    for i, j, k, l, value in tests.pairs:
        r.F.ban((left.table[i, j], int(value)), (right.table[k, l], int(not value)))
    r.stats["port tests"] += len(tests.unary) + len(tests.pairs)


class Single:
    def __init__(self, x, face):
        self.x = x
        self.right = face

    def rows(self, z):
        yield self.x, self.right.row(z)


class Channel:
    """A maximal stretch of full columns with or without two formal openings."""

    def __init__(self, L, R, left):
        self.L, self.R = L, R
        self.owner = r = left.owner
        first = last = (0, 0, 0)
        outgoing = 0
        changes = []
        if r.bits.write:
            changes = r.source.changes(L, R)
            if changes:
                first = r.source.opening(changes[0])
                last = r.source.opening(changes[-1])
                outgoing = int(len(r.source.phases(R)[0]) == r.base[0])
        self.used = L < R and r.bits.bit(int(bool(changes)))
        if not self.used:
            self.begin = Conservative(left, L, R)
            self.right = self.begin.right.observed(R)
            r.stats["conservative runs"] += 1
            return
        x, p, q = (r.bits.number(t) for t in first)
        y, s, t = (r.bits.number(t) for t in last)
        kind = r.bits.bit(outgoing)
        need(L < x <= y <= R, "misplaced transfer")
        need(x < y or kind != left.surplus(), "same type single transfer")
        self.x, self.y = x, y
        self.start, self.end = (p, q), (s, t)
        self.begin = Conservative(left, L, x)
        self.before = self.begin.right.core(x, self.start)
        full, self.after = self.before.restored(y, self.end, kind)
        impose(self.before, self.after, self.start, self.end, x, y)
        self.finish = Conservative(full, y - 1, R)
        self.right = self.finish.right.observed(R)
        r.stats["opening runs"] += 1
        r.stats["middle columns"] += y - x
        if x == y:
            r.stats["single transfers"] += 1
        elif self.opposed():
            r.stats["opposed ports"] += 1
        else:
            r.stats["comparable ports"] += 1

    def opposed(self):
        p, q = self.start
        s, t = self.end
        return (p - s) * (q - t) < 0

    def rows(self, z):
        if not self.used:
            yield from self.begin.rows(z, self.L, self.R)
            return
        yield from self.begin.rows(z, self.L, self.x - 1)
        if self.x < self.y:
            if self.opposed():
                from opposed_rows import opposed_rows as build
            else:
                from comparable_rows import comparable_rows as build
            a, b = self.owner.dims
            left = rebase(self.before.row(z), a, b, -self.x)
            right = rebase(self.after.row(z), a, b, -self.x)
            data = build(a, b, self.y - self.x, left, right, self.start, self.end)
            need(
                data is not None and len(data) == self.y - self.x, "unrealized opening"
            )
            for x, row in enumerate(data, self.x):
                yield x, rebase(row, a, b, self.x)
        yield from self.finish.rows(z, self.y, self.R)


class Transcript:
    """All data-dependent work follows the two-field-per-vacancy length guard."""

    def __init__(self, z, *, raw=None, tiles=None):
        self.z = z
        self.W, self.H, a, b, _ = z
        self.dims = a, b
        self.P = a * b
        low, self.cap = limits_core(*z)
        self.base = side_counts(self.H, a, b)
        self.F = Logic()
        self.stats = Counter()
        self.k = z.waste
        if raw is not None:
            need(
                type(raw) is bytes
                and low <= 8 * len(raw)
                and len(raw) <= (self.cap + 7) // 8,
                "word length",
            )
            self.source = None
        else:
            self.source = Source(z, tiles)
        self.bits = Bits(self.W.bit_length(), raw)
        self.holes = defaultdict(list)
        last = (-1, -1)
        for i in range(self.k):
            p, q = self.source.vacancies[i] if self.bits.write else (0, 0)
            x, y = self.bits.number(p), self.bits.number(q)
            need(last < (x, y) and x < self.W and y < self.H, "bad vacancy list")
            self.holes[x].append(y)
            last = x, y
        self.stats["vacancy columns"] = len(self.holes)

    def source_ranks(self, x, y):
        return self.source.ranks(x, y) if self.bits.write else (0, 0)

    def record(self):
        counts = [
            self.bits.number(len(self.source.phases(0)[k]) if self.bits.write else 0)
            for k in (0, 1)
        ]
        need(
            sum(h * c for h, c in zip(self.dims, counts)) + len(self.holes.get(0, ()))
            == self.H
        )
        state = Face(self, [(0,) * c for c in counts]).observed(0)
        self.pieces = []
        x = 0
        while x < self.W:
            if x in self.holes:
                item = Single(x, state)
            else:
                last = x
                while last + 1 < self.W and last + 1 not in self.holes:
                    last += 1
                item = Channel(x, last, state)
                x = last
            self.pieces.append(item)
            x += 1
            if x < self.W:
                state = dirty(item.right, x)
        self.bits.finish(self.cap)
        self.stats["variables"] = len(self.F.keys) - 1
        self.stats["clauses"] = len(self.F.bans) - 1
        self.stats["data bits"] = self.bits.i

    def pack(self):
        """Check every column and every boundary in physical coordinates."""
        z = self.F.solution()
        out = []
        expected = {}
        column = 0
        for piece in self.pieces:
            for x, row in piece.rows(z):
                need(x == column, "missing column")
                y = 0
                holes = self.holes.get(x, ())
                p = 0
                future = {}
                for c in row:
                    while p < len(holes) and holes[p] == y:
                        y += 1
                        p += 1
                    k = int(c < 0)
                    h, w = self.dims[k], self.dims[1 - k]
                    phase = ~c if k else c
                    t = x - (x - phase) % w
                    need(
                        0 <= phase < w and 0 <= t <= self.W - w and y + h <= self.H,
                        "wall condition",
                    )
                    rect = (t, y, w, h)
                    if t == x:
                        out.append(rect)
                    else:
                        need(expected.pop(y, None) == rect, "missing incoming tile")
                    if t + w > x + 1:
                        future[y] = rect
                    y += h
                while p < len(holes) and holes[p] == y:
                    y += 1
                    p += 1
                need(
                    not expected and y == self.H and p == len(holes),
                    "uncovered or lost tile",
                )
                expected = future
                column += 1
        need(column == self.W and not expected and len(out) == self.z.n, "wrong total")
        return out


def encode_core(W, H, a, b, n, tiles, stats=None):
    """Encode an explicit kernel placement of records (x,y,width,height)."""
    rec = Transcript(wk.Instance(W, H, a, b, n), tiles=tiles)
    rec.record()
    if stats is not None:
        stats.update(rec.stats)
    return bytes(rec.bits.raw)


def decode_core(W, H, a, b, n, raw, stats=None):
    """Return a checked kernel placement, or None on rejection."""
    if type(raw) is not bytes:
        return None
    try:
        rec = Transcript(wk.Instance(W, H, a, b, n), raw=raw)
        rec.record()
        out = rec.pack()
        if stats is not None:
            stats.update(rec.stats)
        return out
    except (
        ValueError,
        ArithmeticError,
        AssertionError,
        KeyError,
        IndexError,
        StopIteration,
    ):
        return None


def _turn(g, swap):
    x, y, w, h, c, r = g
    return wk.Grid(y, x, h, w, r, c) if swap else wk.Grid(*g)


def _prepare(X):
    plan = wk.reduce_pallet(*X)
    if plan.answer is not None:
        return plan, None, False
    w, h, a, b, n = plan.core
    z = wk.Instance(max(w, h), min(w, h), a, b, n)
    limits_core(*z)
    return plan, z, w < h


def encode(A, B, u, v, n, grids, stats=None):
    """Encode a geometric kernel packing, or an empty arithmetic YES."""
    plan, z, swap = _prepare((A, B, u, v, n))
    if z is None:
        need(plan.answer and type(grids) in (tuple, list) and not grids)
        return b""
    need(wk.check_grids(plan.core, grids))
    oriented = [_turn(g, swap) for g in grids]
    tiles = [
        (x + w * i, y + h * j, w, h)
        for x, y, w, h, c, r in oriented
        for i in range(c)
        for j in range(r)
    ]
    return encode_core(*z, tiles, stats=stats)


def coalesce(tiles):
    """Merge consecutive equal rectangles along each axis before lifting."""
    cells = sorted(tiles, key=lambda r: (r[1], r[0]))
    bands = []
    for x, y, w, h in cells:
        if bands:
            p, q, u, v, c = last = bands[-1]
            if (y, w, h) == (q, u, v) and x == p + c * u:
                bands[-1] = (*last[:4], c + 1)
                continue
        bands.append((x, y, w, h, 1))
    out = []
    for x, y, w, h, c in sorted(bands):
        if out:
            p, q, u, v, s, t = last = out[-1]
            if (x, w, h, c) == (p, u, v, s) and y == q + t * v:
                out[-1] = wk.Grid(*last[:5], t + 1)
                continue
        out.append(wk.Grid(x, y, w, h, c, 1))
    return out


def decode(A, B, u, v, n, raw, stats=None):
    """Return verified original grids, () on arithmetic YES, or None outside the branch or on rejection."""
    if type(raw) is not bytes:
        return None
    try:
        plan, z, swap = _prepare((A, B, u, v, n))
        if z is None:
            return () if plan.answer and not raw else None
        out = decode_core(*z, raw, stats=stats)
        if out is None:
            return None
        return tuple(plan.lift([_turn(g, swap) for g in coalesce(out)]))
    except (ValueError, ArithmeticError):
        return None


def verify(A, B, u, v, n, raw):
    return decode(A, B, u, v, n, raw) is not None


def main():
    import argparse
    from pathlib import Path

    def positive(text):
        return int(text, 2 if text.lower().startswith("0b") else 10)

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("A", "B", "u", "v", "n"):
        parser.add_argument(name, type=positive)
    parser.add_argument(
        "--word", required=True, type=Path, help="path to the hexadecimal word"
    )
    args = parser.parse_args()
    try:
        data = bytes.fromhex(args.word.read_text("ascii"))
    except ValueError:
        print("rejected")
        return
    stats = Counter()
    answer = decode(args.A, args.B, args.u, args.v, args.n, data, stats)
    if answer is None:
        print("rejected or outside the at-most-two-fillings branch")
    elif not answer:
        print("accepted by arithmetic")
    else:
        n = (
            f"{args.n} tiles"
            if args.n.bit_length() <= 128
            else f"{args.n.bit_length()}-bit tile count"
        )
        print("accepted", n, "|", len(answer), "original grids")
        print(
            stats["data bits"],
            "data bits |",
            stats["opening runs"],
            "run with openings |"
            if stats["opening runs"] == 1
            else "runs with openings |",
            stats["middle columns"],
            "interior columns",
        )


if __name__ == "__main__":
    main()
