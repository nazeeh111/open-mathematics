"""Compact chains and edge-to-edge cuts.

Coordinates of records use the normalized pallet in a chosen axis order.
Reader.tile_at returns a single tile in the original physical coordinates.
Coordinates, run lengths, counts and child indices are all binary integers.
A bit-string certificate is untrusted. Neither verification nor indexing
visits individual tiles other than the one requested.
"""

from dataclasses import dataclass
from math import gcd

from chain_records import Move, Node, _Layout, _split
from cyclic import Grid, normalized


@dataclass(frozen=True, slots=True)
class Strip:
    """Fill a width exactly by columns. Each column is filled from below."""

    width: int
    height: int
    swap: bool = False


@dataclass(frozen=True, slots=True)
class Repeat:
    child: int
    copies: int = 1


@dataclass(frozen=True, slots=True)
class Cut:
    """Stack bottom to top (False), or lay side by side (True)."""

    width: int
    height: int
    children: tuple
    vertical: bool = False


def _require(ok):
    if not ok:
        raise ValueError("invalid chain and cut certificate")


def _int(x):
    _require(type(x) is int)
    return x


def _bool(x):
    _require(type(x) is bool)
    return "1" if x else "0"


def _nat(n):
    _require(_int(n) >= 0)
    binary = bin(n + 1)[2:]
    return "0" * (len(binary) - 1) + binary


def _signed(n):
    return _nat(2 * n if _int(n) >= 0 else -2 * n - 1)


def encode(nodes, transpose=False):
    """Canonical length-delimited words, using gamma codes of n+1."""

    _require(type(nodes) is tuple)
    result = [_bool(transpose), _nat(len(nodes))]
    for node in nodes:
        _require(type(node) in (Node, Strip, Cut))
        if type(node) is Node:
            result.append("00")
        else:
            result.append("01" if type(node) is Strip else "10")
        result.extend((_nat(node.width), _nat(node.height)))
        if type(node) is Cut:
            _require(type(node.children) is tuple)
            result.extend((_bool(node.vertical), _nat(len(node.children))))
            for r in node.children:
                _require(type(r) is Repeat)
                result.extend((_nat(r.child), _nat(r.copies)))
        else:
            result.append(_bool(node.swap))
            if type(node) is Node:
                _require(type(node.moves) is tuple)
                result.append(_nat(len(node.moves)))
                for m in node.moves:
                    _require(type(m) is Move)
                    result.extend((_signed(m.u), _signed(m.v), _nat(m.copies),
                                   _nat(_int(m.child) + 1)))
    return "".join(result)


def decode(bits):
    """Parse only. Geometric and reference checks are made by Reader."""

    _require(type(bits) is str and set(bits) <= {"0", "1"})
    pos = 0

    def take(n):
        nonlocal pos
        _require(pos + n <= len(bits))
        pos += n
        return bits[pos - n:pos]

    def nat():
        nonlocal pos
        first = bits.find("1", pos)
        _require(first >= 0)
        width = first - pos + 1
        pos = first
        return int(take(width), 2) - 1

    def signed():
        x = nat()
        return -1 - x // 2 if x % 2 else x // 2

    def items():
        count = nat()
        _require(count <= len(bits) - pos)
        return range(count)

    transpose = take(1) == "1"
    nodes = []
    for _ in items():
        tag, w, h, flag = take(2), nat(), nat(), take(1) == "1"
        if tag == "00":
            moves = tuple(Move(signed(), signed(), nat(), nat() - 1) for _ in items())
            nodes.append(Node(w, h, moves, flag))
        elif tag == "01":
            nodes.append(Strip(w, h, flag))
        elif tag == "10":
            groups = tuple(Repeat(nat(), nat()) for _ in items())
            nodes.append(Cut(w, h, groups, flag))
        else:
            raise ValueError("reserved tag")
    _require(pos == len(bits))
    return tuple(nodes), transpose


def _periods(w, a, b):
    """One less than the number of filling sums. Reject no filling sum."""

    _, units = _split(w, b, a)
    return units // b


class _Columns:
    def __init__(self, node, a, b):
        self.W, self.H = node.width, node.height
        _require(self.W % a == 0)
        self.a, self.b = a, b
        self.columns = self.W // a
        self.count = self.columns * (self.H // b)

    def locate(self, index):
        row, col = divmod(index, self.columns)
        return Grid(col * self.a, row * self.b, self.a, self.b, 1, 1)


class _Join:
    def __init__(self, node, a, b, earlier, p):
        self.W, self.H = node.width, node.height
        self.count = 0
        _require(type(node.vertical) is bool and type(node.children) is tuple)
        self.vertical = node.vertical
        self.runs = []
        total = pieces = 0
        for r in node.children:
            _require(type(r) is Repeat)
            _require(0 <= _int(r.child) < len(earlier) and _int(r.copies) > 0)
            child = earlier[r.child]
            if self.vertical:
                _require(child.H == self.H)
                step = child.W
                _require(step % a == 0 or step % b == 0 or _periods(step, a, b) < p)
            else:
                _require(child.W == self.W)
                step = child.H
            total += r.copies * step
            pieces += r.copies
            self.count += r.copies * child.count
            self.runs.append((r.child, r.copies, child.count, step))
        _require(pieces >= 2 and total == (self.W if self.vertical else self.H))

    def locate(self, index):
        offset = 0
        for child, copies, count, step in self.runs:
            if index < copies * count:
                j, index = divmod(index, count)
                offset += step * j
                return (child, offset, 0, index) if self.vertical else (
                    child, 0, offset, index)
            index -= copies * count
            offset += copies * step
        raise ValueError("missing child")


class Reader:
    """All positions returned by tile_at use the original units and axes."""

    def __init__(self, A, B, u, v, nodes, *, transpose=False):
        W, H, a, b, _ = normalized(A, B, u, v, 1)
        _require(type(transpose) is bool and type(nodes) is tuple and nodes)
        self.g = gcd(u, v)
        self.transpose = transpose
        if transpose:
            W, H = H, W
        a, b = sorted((a, b))
        self._parts = []
        for node in nodes:
            _require(type(node) in (Strip, Cut, Node))
            _require(0 < _int(node.width) <= W and 0 < _int(node.height) <= H)
            p = _periods(node.width, a, b)
            _split(node.height, a, b)
            if type(node) is Cut:
                part = _Join(node, a, b, self._parts, p)
            else:
                _require(type(node.swap) is bool)
                x, y = (b, a) if node.swap else (a, b)
                if type(node) is Node:
                    _require(type(node.moves) is tuple)
                    part = _Layout(node, x, y, self._parts)
                else:
                    part = _Columns(node, x, y)
            _require(0 <= part.count * a * b <= part.W * part.H)
            self._parts.append(part)
        self.count = self._parts[-1].count

    @classmethod
    def from_bits(cls, A, B, u, v, bits):
        nodes, transpose = decode(bits)
        return cls(A, B, u, v, nodes, transpose=transpose)

    def tile_at(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("tile outside the packing")
        x = y = 0
        i = len(self._parts) - 1
        while True:
            result = self._parts[i].locate(index)
            if type(result) is Grid:
                x += result.x
                y += result.y
                w, h, g = result.w, result.h, self.g
                if self.transpose:
                    x, y, w, h = y, x, h, w
                return Grid(x * g, y * g, w * g, h * g, 1, 1)
            i, dx, dy, index = result
            x += dx
            y += dy


def verify(A, B, u, v, n, bits):
    """Decide acceptance for the original five positive binary integers."""

    try:
        normalized(A, B, u, v, n)
        return Reader.from_bits(A, B, u, v, bits).count >= n
    except ValueError:
        return False


def staircase(prefix, W, H, a, b, panels):
    """Build the sorted stack with a bottom board on each width.

    The distinguished tile side 'a' divides W and may be the longer side.
    'prefix' is a tuple of earlier nodes. 'panels' is a tuple of Repeat
    records selecting some of those nodes. The remaining height must admit
    a filling sum. The returned tuple needs no new instruction type.
    """

    _require(type(prefix) is tuple and type(panels) is tuple)
    _require(all(type(x) is int and x > 0 for x in (W, H, a, b)))
    _require(gcd(a, b) == 1 and W % a == 0)
    p, i = divmod(W // a, b)
    _require(p > 0 and i > 0)
    core = p * a * b
    nodes = list(prefix)
    groups = {}
    h = H
    for r in panels:
        _require(type(r) is Repeat and 0 <= _int(r.child) < len(prefix))
        _require(_int(r.copies) > 0)
        tile = prefix[r.child]
        _require(core < tile.width <= W and tile.width % a == 0)
        groups.setdefault(tile.width, []).append(r)
        h -= tile.height * r.copies
    _require(h >= 0)

    def add(n):
        nodes.append(n)
        return len(nodes) - 1

    def join(w, h, blocks, vertical=False):
        if len(blocks) == 1 and blocks[0].copies == 1:
            return blocks[0].child
        return add(Cut(w, h, tuple(blocks), vertical))

    current = None
    width = core
    if h:
        d, t = _split(h, a, b)
        strips = []
        for size, swap in ((d * a, b > a), (t * b, a > b)):
            if size:
                strips.append(Repeat(add(Strip(core, size, swap))))
        current = join(core, h, strips)
    for w in sorted(groups.keys() | {W}):
        if w > width and h:
            side = add(Strip(w - width, h, a > b))
            current = join(w, h, [Repeat(current), Repeat(side)], True)
        width = w
        if w in groups:
            stack = groups[w].copy()
            for r in stack:
                h += prefix[r.child].height * r.copies
            if current is not None:
                stack.append(Repeat(current))
            current = join(w, h, stack)
    _require(h == H and current is not None)
    if current != len(nodes) - 1:
        nodes.append(nodes[current])
    return tuple(nodes)
