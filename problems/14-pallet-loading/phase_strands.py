"""Read a packing from births, deaths and order within two lists.

Each nonempty band has a positive lifetime [left,right), a number of
stacked rows and a zero-based insertion rank in its own list at birth.
An A band has row height a, a B band has row height b, after gcd
normalization and ordering a <= b. Vacancies V sit in the A list,
with height in unit cells and optional prescribed bottom. They stay
fixed. No ordering *between* the two lists is sent.

read() returns physical arrays in original units. The vacancy coordinates
refer to the normalized board, which can exclude two strips narrower
than the gcd. No loop iterates over the lifetime, width, height or count.
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import chain
from math import gcd
from typing import NamedTuple

from waste_kernel import Grid, Instance, check_grids, normalize


class Band(NamedTuple):
    kind: str
    left: int
    right: int
    count: int
    rank: int
    y: int | None = None


class Layout(NamedTuple):
    grids: tuple[Grid, ...]
    vacancies: tuple[tuple[int, int, int, int], ...]  # lower left, width, height


def _require(test, why):
    if not test:
        raise ValueError(why)


def _shape(z, r):
    if r.kind == "V":
        return 0, r.count
    return (z.b, z.a) if r.kind == "A" else (z.a, z.b)


def _check(z, bands):
    _require(min(z[:4]) > 0 and z.n >= 0 and z.waste >= 0, "insufficient area")
    _require(type(bands) in (list, tuple) and bands, "empty or invalid list")
    total = 0
    for r in bands:
        _require(
            type(r) is Band and type(r.kind) is str and r.kind in ("A", "B", "V"),
            "invalid kind",
        )
        _require(all(type(v) is int for v in r[1:5]), "noninteger record")
        _require(
            0 <= r.left < r.right <= z.W and 1 <= r.count <= z.H and 0 <= r.rank < len(bands),
            "range",
        )
        w, h = _shape(z, r)
        if w:
            _require(r.y is None and (r.right - r.left) % w == 0, "a tile would be cut")
            total += (r.right - r.left) // w * r.count
        elif r.y is not None:
            _require(type(r.y) is int and 0 <= r.y <= z.H - h, "vacancy")
    _require(total == z.n, "wrong tile count")


def encode(A, B, a, b, n, bands):
    """Serialize records. Call read or verify to check the geometry."""
    z = normalize(A, B, a, b, n)
    _check(z, bands)
    g = len(bands)
    pieces = ["0" * (g.bit_length() - 1) + bin(g)[2:]]
    for r in bands:
        pieces.append({"A": "00", "B": "01", "V": "10" if r.y is None else "11"}[r.kind])
        for v, bound in ((r.left, z.W), (r.right, z.W), (r.count, z.H), (r.rank, g)):
            pieces.append(format(v, "0%db" % bound.bit_length()))
        if r.y is not None:
            pieces.append(format(r.y, "0%db" % z.H.bit_length()))
    return "".join(pieces)


def _decode(z, bits):
    _require(type(bits) is str and bits and not set(bits) - {"0", "1"}, "expected bits")
    k = bits.find("1")
    _require(0 <= k and 2 * k < len(bits), "missing header")
    g = int(bits[k : 2 * k + 1], 2)
    pos = 2 * k + 1
    fixed = 2 + 2 * z.W.bit_length() + z.H.bit_length() + g.bit_length()
    _require(g * fixed <= len(bits) - pos, "truncated list")

    def take(d):
        nonlocal pos
        pos += d
        _require(pos <= len(bits), "truncated record")
        return int(bits[pos - d : pos], 2)

    out = []
    for _ in range(g):
        t = take(2)
        out.append(
            Band(
                "ABVV"[t],
                take(z.W.bit_length()),
                take(z.W.bit_length()),
                take(z.H.bit_length()),
                take(g.bit_length()),
                take(z.H.bit_length()) if t == 3 else None,
            )
        )
    _require(pos == len(bits), "trailing data")
    _check(z, out)
    return out


def _order(old, ids, bands, x):
    """New ranks refer to the finished list, even for simultaneous births."""
    slots = [None] * len(ids)
    for i in ids:
        if bands[i].left == x:
            k = bands[i].rank
            _require(k < len(slots) and slots[k] is None, "insertion rank")
            slots[k] = i
    keep = iter(i for i in old if bands[i].right > x)
    return tuple(next(keep) if i is None else i for i in slots)


def _residue(a, b, x, y):
    # First band has width b, second width a. Includes a = 1.
    return (x + b * ((y - x) * pow(b, -1, a) % a)) % (a * b)


@dataclass
class _Slab:
    l: int
    r: int  # last unit column, inclusive
    u: tuple[int, ...]  # A and V
    v: tuple[int, ...]  # B
    period: int
    residue: dict
    lo: dict
    hi: dict

    def propagate(self, forward):
        """Propagate truth horizontally and along the two order implications.

        For a forward pass, a value t means every column from l through t
        is true. The backward table stores suffixes instead.
        """
        table = self.lo if forward else self.hi
        other = self.hi if forward else self.lo
        absent = self.l - 1 if forward else self.r + 1
        end = self.r if forward else self.l
        choose = max if forward else min
        changed = False
        prev_i = None
        for i in self.u:
            prev_j = None
            for j in reversed(self.v):
                p = i, j
                t = choose(
                    table.get(p, absent),
                    table.get((prev_i, j), absent),
                    table.get((i, prev_j), absent),
                )
                if t != absent:
                    c = self.residue[p]
                    if c is None:
                        t = end  # a vacancy cannot move
                    elif forward:
                        t = min(end, t + (c - t - 1) % self.period)
                    else:
                        t = max(end, t - (t - c) % self.period)
                    table[p] = t
                    if t == end and p not in other:
                        other[p] = end
                        changed = True
                prev_j = j
            prev_i = i
        return changed

    def before(self, i, j, x):
        # Keep equal endpoint bits constant. Intersecting two sets
        # closed under the order implications gives another closed set.
        p = i, j
        return (
            (p in self.lo and p in self.hi)
            or x <= self.lo.get(p, self.l - 1)
            or x >= self.hi.get(p, self.r + 1)
        )

    def heights(self, heights, x):
        y, bottom = 0, {}
        for i in self.u:
            bottom[i] = y + sum(heights[j] for j in self.v if self.before(i, j, x))
            y += heights[i]
        y = 0
        for j in self.v:
            bottom[j] = y + sum(heights[i] for i in self.u if not self.before(i, j, x))
            y += heights[j]
        return bottom

    def cuts(self):
        return sorted(
            {self.l}
            | {t + 1 for p, t in self.lo.items() if p not in self.hi and t < self.r}
            | {t for p, t in self.hi.items() if p not in self.lo}
        )


def _slabs(z, bands, heights):
    positions = sorted({0, z.W} | {x for r in bands for x in (r.left, r.right)})
    u = v = ()
    for l, end in zip(positions, positions[1:]):
        ids = [i for i, r in enumerate(bands) if r.left <= l < r.right]
        _require(sum(heights[i] for i in ids) == z.H, "incorrect stack height")
        u = _order(u, [i for i in ids if bands[i].kind != "B"], bands, l)
        v = _order(v, [i for i in ids if bands[i].kind == "B"], bands, l)
        residue = {
            (i, j): None
            if bands[i].kind == "V"
            else _residue(z.a, z.b, bands[i].left, bands[j].left)
            for i in u
            for j in v
        }
        yield _Slab(l, end - 1, u, v, z.a * z.b, residue, {}, {})


def _thresholds(slabs, heights, e, i):
    """Sorted possible bottoms and literals for the successive thresholds.

    The bit always means B is below A or V. For a B band we store the
    *complement* of [bottom >= threshold] on both sides of a seam.
    """
    s = slabs[e // 2]
    flip = i in s.v
    own, opp = (s.v, s.u) if flip else (s.u, s.v)
    levels = [sum(heights[u] for u in own[: own.index(i)])]
    literals = [not flip]
    for j in opp:
        levels.append(levels[-1] + heights[j])
        literals.append((e, j, i) if flip else (e, i, j))
    literals.append(flip)
    return levels, literals


def _equations(z, bands, heights, slabs):
    from bisect import bisect_left

    for k, s in enumerate(slabs):
        if k == 0:
            continue
        e = 2 * k
        for i in s.u + s.v:
            r = bands[i]
            w, _ = _shape(z, r)
            if r.left == s.l or (w and (s.l - r.left) % w == 0):
                continue
            a, u = _thresholds(slabs, heights, e - 1, i)
            b, v = _thresholds(slabs, heights, e, i)
            for d in sorted(set(a + b)):
                yield u[bisect_left(a, d)], v[bisect_left(b, d)]
    for i, r in enumerate(bands):
        if r.y is None:
            continue
        k = next(k for k, s in enumerate(slabs) if s.l == r.left)
        a, u = _thresholds(slabs, heights, 2 * k, i)
        for d in sorted(set(a + [r.y])):
            yield u[bisect_left(a, d)], r.y >= d


def _complete(z, bands, heights, slabs, extra_equations=()):
    """Find the least set of true endpoint bits under all implications."""
    edges = defaultdict(set)
    for u, v in chain(_equations(z, bands, heights, slabs), extra_equations):
        for bit in (u, v):
            if type(bit) is bool:
                continue
            _require(
                type(bit) is tuple and len(bit) == 3 and all(type(k) is int for k in bit),
                "invalid comparison",
            )
            e, i, j = bit
            _require(
                0 <= e < 2 * len(slabs) and (i, j) in slabs[e // 2].residue,
                "comparison outside its slab",
            )
        if u != v:
            edges[u].add(v)
            edges[v].add(u)
    # Endpoints, never individual columns, enter this queue.
    queue = deque([True])
    reached = {True}
    while queue:
        u = queue.popleft()
        if type(u) is tuple:
            e, i, j = u
            s = slabs[e // 2]
            seeds = s.lo if e % 2 == 0 else s.hi
            if (i, j) not in seeds:
                seeds[i, j] = s.l if e % 2 == 0 else s.r
                # Search from this end. Any new truth at the far end is
                # already propagated along the entire slab by this pass.
                s.propagate(e % 2 == 0)
                for side, table in enumerate((s.lo, s.hi)):
                    for a, b in table:
                        v = (2 * (e // 2) + side, a, b)
                        if v not in reached:
                            reached.add(v)
                            queue.append(v)
        for v in edges[u]:
            _require(v is not False, "inconsistent order constraints")
            if v not in reached:
                queue.append(v)
                reached.add(v)


def _layout(z, bands, heights, slabs):
    open_bands, tiles, holes = {}, [], []

    def close(i, end):
        start, y = open_bands.pop(i)
        r = bands[i]
        w, h = _shape(z, r)
        if w:
            _require((end - start) % w == 0, "mid-tile change")
            tiles.append(Grid(start, y, w, h, (end - start) // w, r.count))
        else:
            _require((start, end) == (r.left, r.right), "moving vacancy")
            _require(r.y is None or r.y == y, "displaced vacancy")
            holes.append((start, y, end - start, h))

    for s in slabs:
        for x in s.cuts():
            bottoms = s.heights(heights, x)
            for i in list(open_bands):
                if open_bands[i][1] != bottoms.get(i):
                    close(i, x)
            for i, y in bottoms.items():
                open_bands.setdefault(i, (x, y))
    for i in list(open_bands):
        close(i, z.W)
    return Layout(tuple(tiles), tuple(sorted(holes)))


def check_layout(z, result):
    """Direct physical check, independent of the implication algorithm."""
    if (
        type(result) is not Layout
        or type(result.vacancies) not in (list, tuple)
        or not check_grids(z, result.grids)
    ):
        return False
    if any(type(r) not in (list, tuple) or len(r) != 4 for r in result.vacancies):
        return False
    area = 0
    boxes = [(x, y, x + w * c, y + h * r) for x, y, w, h, c, r in result.grids]
    for x, y, w, h in result.vacancies:
        if any(type(v) is not int for v in (x, y, w, h)) or min(x, y) < 0 or min(w, h) <= 0:
            return False
        if x + w > z.W or y + h > z.H:
            return False
        for l, d, r, u in boxes:
            if x < r and l < x + w and y < u and d < y + h:
                return False
        boxes.append((x, y, x + w, y + h))
        area += w * h
    return area == z.waste


def _solve(z, bands, extra_equations=()):
    _check(z, bands)
    heights = [_shape(z, r)[1] * (1 if r.kind == "V" else r.count) for r in bands]
    slabs = list(_slabs(z, bands, heights))
    _complete(z, bands, heights, slabs, extra_equations)
    result = _layout(z, bands, heights, slabs)
    _require(check_layout(z, result), "failed physical check")
    return result


def solve(z, bands, extra_equations=()):
    """Complete a normalized record list, optionally equating endpoint bits.

    Each extra equation equates two Booleans or comparison variables.
    The variable (2*s+face,i,j) means that B band j precedes A or V band i
    on the first (face 0) or last (face 1) column of slab s. Slabs are
    numbered from zero between successive distinct record endpoints.
    """
    _require(
        type(z) is Instance
        and type(z.n) is int
        and z.n >= 0
        and normalize(*z[:4], 1)[:4] == z[:4],
        "unnormalized board",
    )
    return _solve(z, bands, extra_equations)


def read(A, B, a, b, n, bits):
    """Check a word and produce the tile grids in the original units."""
    z = normalize(A, B, a, b, n)
    result = _solve(z, _decode(z, bits))
    g = gcd(a, b)
    grids = tuple(Grid(x * g, y * g, w * g, h * g, c, r) for x, y, w, h, c, r in result.grids)
    _require(check_grids(Instance(A, B, a, b, n), grids), "invalid lift")
    return Layout(grids, result.vacancies)


def verify(A, B, a, b, n, bits):
    try:
        read(A, B, a, b, n, bits)
    except ValueError:
        return False
    return True
