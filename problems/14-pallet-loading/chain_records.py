"""A verifier for recursive chains of grids with rectangular gaps.

The two fields u,v of Move are the signed integers alpha,beta of the
paper. Counts in a Move are in binary. Child numbers refer to earlier
nodes in the tuple. Index -1 leaves the gap empty. Horizontal tiles
have size b by a at a node with side order a,b. With swap=False the
vertical tile is narrow. All coordinates use normalized units.
"""

from dataclasses import dataclass

from cyclic import Grid, normalized


@dataclass(frozen=True, slots=True)
class Move:
    u: int
    v: int
    copies: int = 1
    child: int = -1


@dataclass(frozen=True, slots=True)
class Node:
    width: int
    height: int
    moves: tuple
    swap: bool = False


def _require(ok):
    if not ok:
        raise ValueError("invalid chain certificate")


def _split(length, first, second):
    r = length * pow(first, -1, second) % second
    k = (length - first * r) // second
    _require(k >= 0)
    return r, k


def _tile(x, y, w, h, cols, index):
    row, col = divmod(index, cols)
    return Grid(x + w * col, y + h * row, w, h, 1, 1)


@dataclass(frozen=True, slots=True)
class _Run:
    move: Move
    first: int
    later: int
    child_count: int
    p: int
    q: int
    z: int
    dx: int
    dy: int
    gap_x: int
    gap_y: int


class _Layout:
    """Canonical order, with simultaneous reconstruction of all prefixes."""

    def __init__(self, node, a, b, earlier):
        W, H = self.W, self.H = node.width, node.height
        self.a, self.b = a, b
        f, R = _split(W, b, a)
        d, T = _split(H, a, b)
        used_x = used_y = high_x = high_y = loss = 0
        rows = []
        for m in node.moves:
            _require(type(m) is Move)
            _require(all(type(z) is int for z in (m.u, m.v, m.copies, m.child)))
            _require(0 < m.copies <= W + H + W * H and -1 <= m.child < len(earlier))
            X, Y = a * m.u - f * b, d * a - b * m.v
            _require(X * Y >= 0 and abs(X) <= W and abs(Y) <= H)
            child_count = 0
            if m.child >= 0:
                child = earlier[m.child]
                _require((abs(X), abs(Y)) == (child.W, child.H) and X * Y < W * H)
                child_count = child.count
            P, Q = max(0, -(m.u // b)), max(0, -(m.v // a))
            A, B = m.u + P * b, m.v + Q * a
            cost = X * Y - child_count * a * b
            _require(cost >= 0)
            used_x += A * m.copies
            used_y += B * m.copies
            loss += cost * m.copies
            high_x, high_y = max(high_x, P), max(high_y, Q)
            rows.append((P, Q, A, B, X, Y, m, child_count))
        _require(R - used_x >= b * high_x and (R - used_x) % b == 0)
        _require(T - used_y >= a * high_y and (T - used_y) % a == 0)
        _require(loss <= W * H and (W * H - loss) % (a * b) == 0)
        self.count = (W * H - loss) // (a * b)

        # q advances by A*a and z by B*b. The very first step of
        # each run can have a different left boundary from later copies.
        q = W - a * used_x
        p = z = counted = 0
        self.runs = []
        for P, Q, A, B, X, Y, m, n in sorted(rows, key=lambda r: (-r[0], r[1])):
            dx, dy = a * A, b * B
            w = z + dy + Y
            new_p = q + X
            _require(0 <= p <= new_p <= q + dx <= W and 0 <= z <= w <= H)
            first = (q - p) * (w - z) + (new_p - p) * (H - w) + dx * (z + dy)
            later = (f + a * P) * b * (w - z) + dx * (H - Y)
            _require(first % (a * b) == later % (a * b) == 0)
            first, later = first // (a * b) + n, later // (a * b) + n
            self.runs.append(_Run(m, first, later, n, p, q, z, dx, dy, X, Y))
            counted += first + later * (m.copies - 1)
            p = new_p + (m.copies - 1) * dx
            q += m.copies * dx
            z += m.copies * dy
        _require(q == W and p <= W and z <= H and (W - p) % b == (H - z) % a == 0)
        self.end = p, z
        _require(counted + ((W - p) // b) * ((H - z) // a) == self.count)

    def locate(self, index):
        """Return a tile or a child number, offset and local index."""
        a, b = self.a, self.b
        for r in self.runs:
            amount = r.first + (r.move.copies - 1) * r.later
            if index >= amount:
                index -= amount
                continue
            i = 0
            if index >= r.first:
                i, index = divmod(index - r.first, r.later)
                i += 1
            q, z = r.q + i * r.dx, r.z + i * r.dy
            p = r.p if i == 0 else q - r.dx + r.gap_x
            new_p, new_z = q + r.gap_x, z + r.dy
            w = new_z + r.gap_y
            for x, y, X, Y, c, d in (
                (p, z, q, w, b, a),
                (p, w, new_p, self.H, a, b),
                (q, 0, q + r.dx, new_z, a, b),
            ):
                cols = (X - x) // c
                size = cols * ((Y - y) // d)
                if index < size:
                    return _tile(x, y, c, d, cols, index)
                index -= size
            _require(index < r.child_count)
            return r.move.child, min(q, new_p), min(w, new_z), index
        p, z = self.end
        return _tile(p, z, b, a, (self.W - p) // b, index)


class Reader:
    """The last node must match the normalized input pallet exactly."""

    def __init__(self, A, B, u, v, program):
        W, H, a, b, _ = normalized(A, B, u, v, 1)
        a, b = sorted((a, b))
        _require(type(program) is tuple and program)
        self._parts = []
        depths = []
        for x in program:
            _require(
                type(x) is Node and type(x.moves) is tuple and type(x.swap) is bool
            )
            _require(type(x.width) is type(x.height) is int)
            _require(0 < x.width <= W and 0 < x.height <= H)
            first, second = (b, a) if x.swap else (a, b)
            self._parts.append(_Layout(x, first, second, self._parts))
            depths.append(
                1 + max((depths[m.child] for m in x.moves if m.child >= 0), default=0)
            )
        _require((program[-1].width, program[-1].height) == (W, H))
        self.count = self._parts[-1].count
        self.depth = depths[-1]

    def tile_at(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        x = y = 0
        i = len(self._parts) - 1
        while True:
            result = self._parts[i].locate(index)
            if isinstance(result, Grid):
                return Grid(x + result.x, y + result.y, result.w, result.h, 1, 1)
            i, u, v, index = result
            x += u
            y += v


def verify(A, B, u, v, n, program, *, max_depth=None):
    """Decide acceptance without iterating over steps or tiles."""
    normalized(A, B, u, v, n)
    if max_depth is not None and (type(max_depth) is not int or max_depth < 1):
        return False
    try:
        reader = Reader(A, B, u, v, program)
        return reader.count >= n and (max_depth is None or reader.depth <= max_depth)
    except ValueError:
        return False
