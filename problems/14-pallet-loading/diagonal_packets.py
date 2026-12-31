"""A binary certificate for the unit-residue family in diagonal-packets.tex.

Give the five positive original integers to read or verify. A certificate
uses a whole optimum with positive remainder below both reduced sides.
Read the first n tiles to obtain the requested packing. No packet is unrolled.
"""
from bisect import bisect_left, bisect_right, insort
from dataclasses import dataclass
from itertools import accumulate, pairwise
from math import gcd


def require(condition, message="invalid packet certificate"):
    if not condition:
        raise ValueError(message)


def wall_count(W, a, b):
    """Number of filling sums minus one, or -1 when none exists."""
    k = W - b * ((W * pow(b, -1, a)) % a)
    return -1 if k < 0 else k // (a * b)


def sign(bit):
    return 1 - 2 * bit


def initial(s):
    return (1 - s) // 2


@dataclass(frozen=True)
class Packet:
    x: int
    y: int
    sx: int
    sy: int
    m: int = 1


@dataclass(frozen=True)
class Panel:
    """Physical envelope. A repeated panel has m diagonal grids of w by h tiles.

    w,h are the lengths of a tile in the diagonal grids. They are also
    the tile dimensions everywhere in an ordinary (m=1) panel.
    """
    x: int
    y: int
    dx: int
    dy: int
    w: int
    h: int
    m: int = 1
    s: int = 0

    @property
    def count(self):
        return (self.dx * self.dy - (self.m - 1)) // (self.w * self.h)

    def tile(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        w, h, x, y, width = self.w, self.h, self.x, self.y, self.dx
        if self.m > 1:
            C = (self.dx - self.s) // self.m
            D = C + self.s
            slot, index = divmod(index, (C // h) * (D // w))
            i, j = divmod(slot, self.m)
            x += j * C + (self.s if j > i else 0)
            y += i * D - (self.s if i > j else 0)
            if i == j:
                width = D
            else:
                w, h, width = h, w, C
        row, col = divmod(index, width // w)
        return x + col * w, y + row * h, w, h


def check_panels(W, H, a, b, panels):
    """Test envelope geometry and the allowed forms. End events come first."""
    events = []
    for p in panels:
        require((p.w, p.h) in ((a, b), (b, a)))
        require(0 <= p.x < p.x + p.dx <= W and 0 <= p.y < p.y + p.dy <= H)
        require(p.m >= 1)
        if p.m == 1:
            require(p.dx % p.w == 0 and p.dy % p.h == 0)
        else:
            require(p.s in (-1, 1))
            C, excess = divmod(p.dx - p.s, p.m)
            D = C + p.s
            require(excess == 0 and min(C, D) > 0 and p.dy == p.m * D - p.s)
            require(C % p.h == 0 and D % p.w == 0)
        events.extend(((p.x, 1, p.y, p.y + p.dy),
                       (p.x + p.dx, 0, p.y, p.y + p.dy)))
    live = []
    for _, add, y, t in sorted(events):
        if not add:
            live.remove((y, t))
            continue
        j = bisect_left(live, (y, t))
        require(j == 0 or live[j - 1][1] <= y, "overlap")
        require(j == len(live) or t <= live[j][0], "overlap")
        insort(live, (y, t))


class Board:
    """Oriented reduced instance. flags = 2 * swap walls + swap tile lengths."""
    def __init__(self, A, B, a, b, flags=0):
        require(all(type(u) is int and u > 0 for u in (A, B, a, b)))
        require(type(flags) is int and 0 <= flags < 4)
        self.flags = flags
        if flags & 2:
            A, B = B, A
        if flags & 1:
            a, b = b, a
        self.scale = g = gcd(a, b)
        self.a, self.b = a, b = a // g, b // g
        self.W, self.H = W, H = A // g, B // g
        require(min(a, b) >= 3)
        self.N, self.t = divmod(W * H, a * b)
        require(self.N > 0 and 1 <= self.t < min(a, b))
        self.eta = eta = 1 if W % a == 1 else -1
        self.theta = theta = 1 if H % b == b - 1 else -1
        require((W - eta) % a == (H + theta) % b == 0, "wrong unit residues")
        self.p = wall_count(W, a, b)
        self.q = wall_count(H, a, b)
        require(min(self.p, self.q) >= 0, "wall without a filling sum")
        self.X = (W - eta) // a
        self.Y = (H + theta) // b
        self.U = pow(b, -1, a)
        self.Z = (b * self.U - 1) // a
        self.small = 1 if 2 * self.U < a else -1
        self.limit = 160000 * ((self.p + 2) * (self.q + 2))**2
        self.bits = (self.X.bit_length(), self.Y.bit_length(), 1, 1,
                     min(self.X, self.Y).bit_length())

    def span(self, r):
        require(isinstance(r, Packet))
        require(all(type(u) is int for u in (r.x, r.y, r.sx, r.sy, r.m)))
        require(r.sx in (1, -1) and r.sy in (1, -1))
        require(r.m == 1 or (r.m > 1 and r.sx == r.sy == self.small))
        u = self.Z if r.sx == 1 else self.b - self.Z
        v = self.U if r.sy == 1 else self.a - self.U
        require(0 <= r.x < r.x + r.m*u <= self.X)
        require(0 <= r.y < r.y + r.m*v <= self.Y)
        return r.x, r.y, r.x + r.m*u, r.y + r.m*v

    def panel(self, r):
        x, y, u, v = self.span(r)
        return Panel(self.a*x + initial(r.sx) - initial(self.eta),
                     self.b*y - initial(r.sy) + initial(self.theta),
                     self.a*(u-x) + r.sx, self.b*(v-y) - r.sy,
                     self.b, self.a, r.m, r.sx)

    def panels(self, boxes):
        require(1 <= len(boxes) <= self.limit)
        ends = [self.span(r) for r in boxes]
        require(sum(r.sx*r.sy*r.m for r in boxes) == self.t + self.eta*self.theta)
        out = [self.panel(r) for r in boxes]
        xs = sorted({0, self.X} | {z for x, _, u, _ in ends for z in (x, u)})
        ys = sorted({0, self.Y} | {z for _, y, _, v in ends for z in (y, v)})
        start, bottom = initial(self.eta), initial(self.theta)
        vertical = [bottom] * (len(xs)-1)
        for y, v in pairwise(ys):
            hits = sorted((x, u, r) for r, (x, d, u, t) in enumerate(ends) if d <= y < t)
            require(all(left[1] <= right[0] for left, right in pairwise(hits)))
            i, active = start, 0
            for j, (x, u) in enumerate(pairwise(xs)):
                if active < len(hits) and hits[active][0] <= x:
                    l, right, idx = hits[active]
                    r = boxes[idx]
                    if r.y == y:
                        require(vertical[j] == initial(r.sy), "wrong column sign")
                        vertical[j] ^= 1
                    if l == x:
                        require(i == initial(r.sx), "wrong row sign")
                        i ^= 1
                    if u == right:
                        active += 1
                else:
                    out.append(Panel(self.a*x + i - start, self.b*y - vertical[j] + bottom,
                                     self.a*(u-x), self.b*(v-y), self.a, self.b))
            require(i != start, "wrong right wall")
        require(all(k != bottom for k in vertical), "wrong top wall")
        check_panels(self.W, self.H, self.a, self.b, out)
        require(sum(g.count for g in out) == self.N, "wrong capacity")
        return out

    def encode(self, boxes):
        self.panels(boxes)
        data = [format(self.flags, "02b"), format(len(boxes), f"0{self.limit.bit_length()}b")]
        for r in boxes:
            for x, width in zip((r.x, r.y, initial(r.sx), initial(r.sy), r.m), self.bits):
                data.append(format(x, f"0{width}b"))
        return "".join(data)

    def decode(self, data):
        width = self.limit.bit_length()
        start = 2 + width
        require(len(data) >= start)
        count = int(data[2:start], 2)
        require(1 <= count <= self.limit and len(data) == start + count * sum(self.bits))
        pos, boxes = start, []
        for _ in range(count):
            fields = []
            for length in self.bits:
                fields.append(int(data[pos:pos+length], 2))
                pos += length
            x, y, i, k, m = fields
            boxes.append(Packet(x, y, sign(i), sign(k), m))
        return boxes


class Packing:
    def __init__(self, board, n, panels):
        require(type(n) is int and 0 < n <= board.N)
        self.board, self.n, self.panels = board, n, panels
        self.ends = list(accumulate(g.count for g in panels))

    def tile(self, index):
        if type(index) is not int or not 0 <= index < self.n:
            raise IndexError(index)
        i = bisect_right(self.ends, index)
        x, y, w, h = self.panels[i].tile(index - (self.ends[i-1] if i else 0))
        if self.board.flags & 2:
            x, y, w, h = y, x, h, w
        return tuple(self.board.scale * v for v in (x, y, w, h))


def read(A, B, a, b, n, data):
    """Return a coordinate reader, raising ValueError for a rejected word."""
    require(type(data) is str and len(data) >= 2 and not set(data) - {"0", "1"})
    board = Board(A, B, a, b, int(data[:2], 2))
    return Packing(board, n, board.panels(board.decode(data)))


def verify(A, B, a, b, n, data):
    try:
        read(A, B, a, b, n, data)
    except ValueError:
        return False
    return True


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("A", "B", "a", "b", "n"):
        parser.add_argument(name, type=int)
    parser.add_argument("bits", help="binary certificate as a string")
    parser.add_argument("--index", type=int, help="tile index, starting at zero")
    args = parser.parse_args()
    try:
        packing = read(args.A, args.B, args.a, args.b, args.n, args.bits)
        print("accepted", packing.n, "capacity", packing.ends[-1])
        if args.index is not None:
            print("x y width height", *packing.tile(args.index))
    except (ValueError, IndexError):
        parser.error("Invalid instance, certificate or tile index.")
