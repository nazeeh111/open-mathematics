"""Binary rectangular tiling on edge-connected regions with flat holes.

prepare(mask,u,v) returns a Reduction, or None on a necessary rejection.
solve(mask,u,v) returns a checked grid list, or None for impossibility.
A mask is wide_masks.Mask. A grid is (x,y,total_width,total_height,w,h).
The optional max_cells raises OverflowError before a large explicit solve.
prepare and lift are polynomial in the supplied bits. For any fixed number
of holes solve is polynomial in the input size and the numerical shorter
tile side after division by the common divisor.
"""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from itertools import pairwise
from math import gcd

from wide_masks import Mask, verify


def _need(value, message="bad mask data"):
    if not value:
        raise ValueError(message)


def _check(value, message="inconsistent reduction"):
    if not value:
        raise ArithmeticError(message)


def _levels(F):
    ys = sorted({h for c in F.columns for pair in c for h in pair})
    return F.xs, tuple(ys)


def _cells(F):
    xs, ys = _levels(F)
    rank = {y: i for i, y in enumerate(ys)}
    cells = {
        (i, j)
        for i, col in enumerate(F.columns)
        for l, r in col
        for j in range(rank[l], rank[r])
    }
    return xs, ys, cells


def _components(cells):
    rest = set(cells)
    while rest:
        p = rest.pop()
        region = {p}
        todo = [p]
        while todo:
            x, y = todo.pop()
            for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if q in rest:
                    rest.remove(q)
                    todo.append(q)
                    region.add(q)
        yield region


def contours(F, a, b):
    """Check the general domain and return the compressed hole boundaries.

    A boundary is represented by a tuple of graph vertices, in no
    particular cyclic order. Edge words are evaluated without expanding
    a numerical gap. Invalid inputs and holes with a nontrivial word
    raise ValueError.
    """
    from labeled import extend
    from stair_reader import boundary

    _need(isinstance(F, Mask) and type(a) is int and type(b) is int and min(a, b) > 0)
    xs, ys, cells = _cells(F)
    _need(
        cells and len(next(_components(cells))) == len(cells),
        "a nonempty edge-connected region is required",
    )
    box = {(i, j) for i in range(-1, len(xs)) for j in range(-1, len(ys))}
    holes = []
    for c in _components(box - cells):
        if (-1, -1) in c:
            continue
        bd = {
            (xs[i], ys[j]): {(xs[u], ys[v]) for u, v in adj}
            for (i, j), adj in boundary(c).items()
        }
        for d in {a, b}:
            if d > 1:
                _need(
                    extend(bd, {min(bd): ()}, d) is not None,
                    "a hole has nontrivial perimeter word",
                )
        holes.append(tuple(sorted(bd)))
    return tuple(sorted(holes))


def domain(F, a, b):
    """Return None for a disk, or the hole of a supported annulus.

    Merged unit steps on each supporting line are treated as single edges.
    Point contacts in the exterior and multiple boundary components are
    detected before testing areas. Invalid or unsupported inputs raise ValueError.
    """
    _need(isinstance(F, Mask) and type(a) is int and type(b) is int and min(a, b) > 0)
    xs, ys, cells = _cells(F)
    _need(
        cells and len(next(_components(cells))) == len(cells),
        "a nonempty edge-connected region is required",
    )
    box = {(i, j) for i in range(-1, len(xs)) for j in range(-1, len(ys))}
    holes = [c for c in _components(box - cells) if (-1, -1) not in c]
    if not holes:
        return None
    _need(len(holes) == 1, "multiple holes")
    region = holes[0]
    l = min(x for x, y in region)
    r = max(x for x, y in region) + 1
    d = min(y for x, y in region)
    t = max(y for x, y in region) + 1
    _need(len(region) == (r - l) * (t - d), "nonrectangular hole")
    _need(
        all(
            (i, j) in cells or (i, j) in region
            for i in range(l - 1, r + 1)
            for j in range(d - 1, t + 1)
        ),
        "the rectangular hole needs a full one-cell collar",
    )
    w, h = xs[r] - xs[l], ys[t] - ys[d]
    _need(
        all(w % k == 0 or h % k == 0 for k in (a, b)),
        "each tile length must divide at least one hole length",
    )
    return xs[l], ys[d], w, h


def _by_residue(F, g):
    """Split into edge components of equal interval residues.

    An unavailable scaling of one exterior coordinate is a proof of rejection.
    Every computed component is expressed with its own true boundary levels.
    """
    xs, ys, cells = _cells(F)
    colors = {}
    for u, v in cells:
        i, j = u, v
        while (i - 1, v) in cells:
            i -= 1
        while (u, j - 1) in cells:
            j -= 1
        key = xs[i] % g, ys[j] % g
        colors.setdefault(key, set()).add((u, v))
    out = []
    for key, region in sorted(colors.items()):
        for part in _components(region):
            edges = sorted(
                {
                    i + k
                    for i, j in part
                    for k in (0, 1)
                    if (i + 2 * k - 1, j) not in part
                }
            )
            cols = []
            for i in edges[:-1]:
                l = []
                for j in sorted(j for u, j in part if u == i):
                    if l and l[-1][1] == ys[j]:
                        l[-1] = (l[-1][0], ys[j + 1])
                    else:
                        l.append((ys[j], ys[j + 1]))
                cols.append(tuple(l))
            piece = Mask(tuple(xs[i] for i in edges), tuple(cols))
            X, Y = _levels(piece)
            if any(x % g != key[0] for x in X) or any(y % g != key[1] for y in Y):
                return None
            out.append(piece)
    _check(sum(S.area for S in out) == F.area)
    return out


def _mapped(F, fx, fy):
    return Mask(
        tuple(map(fx, F.xs)),
        tuple(tuple((fy(l), fy(r)) for l, r in c) for c in F.columns),
    )


class Axis:
    """Scale a residue class, shorten long gaps, and remember their credits."""

    def __init__(self, values, g, P, bound):
        self.original = tuple(values)
        self.g = g
        self.short = [0]
        for l, r in pairwise(values):
            _check((r - l) % g == 0)
            periods, tail = divmod((r - l) // g - 1, P)
            self.short.append(self.short[-1] + min(periods, bound - 1) * P + tail + 1)
        self.lookup = dict(zip(values, self.short))

    def expand(self, z):
        # Extra periods go immediately after each short gap's left endpoint.
        j = bisect_left(self.short, z)
        _check(0 <= z <= self.short[-1] and j < len(self.short))
        return self.original[j] + self.g * (z - self.short[j])


class SideMap:
    """Change b only. Compare remainders modulo b on both axes together."""

    def __init__(self, F, a, b):
        _need(1 <= a < b and gcd(a, b) == 1)
        X, Y = _levels(F)
        old = sorted({v % b for v in X + Y} | {0, b})
        new = [0]
        for l, r in pairwise(old):
            new.append(new[-1] + 1 + (r - l - 1) % a)
        if new[-1] <= a:
            new[-1] += a
        B = new[-1]
        _check(a < B <= a * (len(old)) and (b - B) % a == 0 and B <= b)
        self.a, self.b, self.B = a, b, B
        self.old, self.new = dict(zip(old, new)), dict(zip(new, old))
        self.inv = pow(a, -1, B)
        self.indices = sorted({r * self.inv % B for r in new})
        self.original = F
        self.mask = _mapped(F, self.forward, self.forward)

    def forward(self, z):
        return z // self.b * self.B + self.old[z % self.b]

    def back(self, z):
        # Collapse the first index onto the retained residues before pulling back.
        i = z * self.inv % self.B
        j = self.indices[bisect_right(self.indices, i) - 1]
        z0 = z - self.a * (i - j)
        return z0 // self.B * self.b + self.new[z0 % self.B]

    def lift(self, grids):
        _need(verify(self.mask, self.a, self.B, grids), "bad compressed tiling")
        out = []
        for x, y, W, H, u, v in grids:
            X, Y = self.back(x), self.back(y)
            U, V = self.back(x + W) - X, self.back(y + H) - Y
            if U and V:
                w, h = (self.a, self.b) if u == self.a else (self.b, self.a)
                out.append((X, Y, U, V, w, h))
        out = tuple(out)
        _check(verify(self.original, self.a, self.b, out), "inverse side change")
        return out


def _pixels(F):
    return {
        (x, y)
        for l, r, c in zip(F.xs, F.xs[1:], F.columns)
        for x in range(l, r)
        for d, t in c
        for y in range(d, t)
    }


def _boundary_parts(cells):
    """Edge graphs of the vertex-connected pieces of the whole boundary."""
    from stair_reader import boundary

    graph = boundary(cells)
    remaining = set(graph)
    parts = []
    while remaining:
        first = min(remaining)
        remaining.remove(first)
        todo = [first]
        piece = {}
        for p in todo:
            piece[p] = graph[p]
            for q in graph[p]:
                if q in remaining:
                    remaining.remove(q)
                    todo.append(q)
        turns = tuple(
            sorted(p for p in piece if len({p[0] == q[0] for q in piece[p]}) > 1)
        )
        _check(turns and turns[0] == first)
        parts.append((piece, turns))
    return tuple(parts)


def _nearby_labels(d, radius):
    """All reduced words of length at most radius, including identity."""
    from itertools import product

    yield ()
    for n in range(1, radius + 1):
        for axis in (0, 1):
            for residues in product(range(1, d), repeat=n):
                yield tuple(((axis + i) % 2, c) for i, c in enumerate(residues))


def _tests(cells, parts):
    """One full row or column interval between each visible pair of parts."""
    owner = {p: i for i, (graph, _) in enumerate(parts) for p in graph}
    best = {}
    if len(parts) == 1:
        return ()
    for k in range(2):
        dx, dy = 1 - k, k
        for x, y in cells:
            if (x - dx, y - dy) in cells:
                continue
            p = x, y
            length = 1
            while (x + length * dx, y + length * dy) in cells:
                length += 1
            q = x + length * dx, y + length * dy
            i, j = owner[p], owner[q]
            if i != j:
                key = (i, j, k)
                value = (length, p, q)
                if key not in best or best[key] > value:
                    best[key] = value
    return tuple((i, j, k, *best[i, j, k]) for i, j, k in sorted(best))


def _assignments(parts, d, h, tests):
    """Try all assignments from short connections in the marked tree.

    A state records one word at the first turn of each assigned component
    and a set of optional auxiliary label edges. The latter represent the
    entrances to unmarked branch vertices between components.
    """
    from labeled import extend, inverse, plus

    relative = []
    for graph, turns in parts:
        f = extend(graph, {turns[0]: ()}, d)
        if f is None:
            return
        relative.append(f)

    start = parts[0][1][0]

    def all_labels(anchors):
        labels = {}
        for j, word in anchors:
            labels.update((p, plus(word, z, d)) for p, z in relative[j].items())
        return labels

    inv = pow(h, -1, d)

    def fits(anchors):
        # In a positive interval of length n, a letter on its axis records
        # a positive number of h-steps modulo d, each needing that much room.
        fixed = dict(anchors)
        for i, j, k, n, p, q in tests:
            if i not in fixed or j not in fixed:
                continue
            left = plus(fixed[i], relative[i][p], d)
            right = plus(fixed[j], relative[j][q], d)
            diff = plus(inverse(left, d), right, d)
            if h * sum(r * inv % d for axis, r in diff if axis == k) > n:
                return False
        return True

    def new_states(anchors, extra):
        done = {j for j, _ in anchors}
        missing = [j for j in range(len(parts)) if j not in done]
        available = extra | {
            plus(word, relative[j][p], d) for j, word in anchors for p in parts[j][1]
        }
        ordered = sorted(available, key=lambda w: (len(w), w))
        for step in _nearby_labels(d, 4):
            for edge in ordered:
                g = plus(edge, step, d)
                x = (start[0] + sum(c for k, c in g if not k)) % d
                y = (start[1] + sum(c for k, c in g if k)) % d
                for j in missing:
                    for q in parts[j][1]:
                        if q[0] % d != x or q[1] % d != y:
                            continue
                        a = plus(g, inverse(relative[j][q], d), d)
                        yield tuple(sorted(anchors + ((j, a),))), extra
        if len(extra) < len(parts) - 2:
            for step in _nearby_labels(d, 3):
                for edge in ordered:
                    g = plus(edge, step, d)
                    if g not in available:
                        yield anchors, extra | {g}

    first = (((0, ()),), frozenset())
    stack = [iter((first,))]
    visited = set()
    yielded = set()
    while stack:
        state = next(stack[-1], None)
        if state is None:
            stack.pop()
            continue
        if state in visited:
            continue
        visited.add(state)
        anchors, extra = state
        if not fits(anchors):
            continue
        if len(anchors) == len(parts):
            if anchors not in yielded:
                yielded.add(anchors)
                yield all_labels(anchors)
        else:
            stack.append(new_states(anchors, extra))


def _explicit(cells, a, b):
    """Solve the bounded-area problem by short boundary assignments."""
    from labeled import solve as labeled_solve

    parts = _boundary_parts(cells)
    tests = _tests(cells, parts)
    for fb in _assignments(parts, b, a, tests):
        if a == 1:
            result = _bars(cells, b, fb)
            if result is not None:
                return result
            continue
        for fa in _assignments(parts, a, b, tests):
            result = labeled_solve(cells, a, b, (fa, fb))
            if result is not None:
                return result
    return None


def _bars(F, d, given):
    """Solve the height-one case by peeling the forced bar at a maximal edge."""
    from labeled import extend, sides
    from stair_reader import append, boundary

    def level(g, axis):
        stem = g[:-1] if g and g[-1][0] == axis else g
        return len(stem) + (stem[0][0] if stem else axis)

    def peel(data):
        cells = set(F)
        result = []
        while cells:
            bd = boundary(cells)
            if extend(bd, data, d) is None:
                return None
            C, p, q, k = max(
                (level(data[p], int(p[0] == q[0])), p, q, int(p[0] == q[0]))
                for p in bd
                for q in bd[p]
                if p < q
            )
            del q
            for j in range(d):
                if level(append(data[p], k, -j, d), 1 - k) == C - 1:
                    break
            else:
                return None
            x, y = p
            if k:
                x -= int((x, y) not in cells)
                y -= j
                tile = (x, y, 1, d)
            else:
                y -= int((x, y) not in cells)
                x -= j
                tile = (x, y, d, 1)
            X, Y, W, H = tile
            used = {(i, j) for i in range(X, X + W) for j in range(Y, Y + H)}
            if not used <= cells:
                return None
            sk = sides([tile])
            extra = extend(sk, {v: data[v] for v in sk if v in data}, d)
            if extra is None:
                return None
            data.update(extra)
            cells -= used
            result.append(tile)
            data = {v: data[v] for v in boundary(cells)}
        return result

    return peel(dict(given))


@dataclass
class Piece:
    original: Mask
    g: int
    a: int
    b: int
    X: Axis
    Y: Axis
    change: SideMap

    @property
    def mask(self):
        return self.change.mask

    def lift(self, grids):
        turn = self.change.lift(grids)
        out = []
        for x, y, W, H, u, v in turn:
            X, Y = self.X.expand(x), self.Y.expand(y)
            U, V = self.X.expand(x + W) - X, self.Y.expand(y + H) - Y
            out.append((X, Y, U, V, u * self.g, v * self.g))
        out = tuple(out)
        _check(
            verify(self.original, self.a * self.g, self.b * self.g, out), "period lift"
        )
        return out

    def explicit(self, max_cells=None):
        F = self.mask
        a, b = self.a, self.change.B
        if F.area % (a * b):
            return None
        if max_cells is not None and F.area > max_cells:
            raise OverflowError("compressed region exceeds requested cell limit")
        tiles = _explicit(_pixels(F), a, b)
        if tiles is None:
            return None
        return tuple((x, y, w, h, w, h) for x, y, w, h in tiles)


@dataclass
class Reduction:
    original: Mask
    u: int
    v: int
    pieces: tuple
    squares: tuple

    def lift(self, records):
        _need(len(records) == len(self.pieces), "missing piece records")
        out = list(self.squares)
        for p, items in zip(self.pieces, records):
            out.extend(p.lift(items))
        result = tuple(out)
        _check(verify(self.original, self.u, self.v, result), "final tiling")
        return result

    def solve(self, max_cells=None):
        records = []
        for p in self.pieces:
            out = p.explicit(max_cells)
            if out is None:
                return None
            records.append(out)
        return self.lift(records)


def prepare(F, u, v):
    contours(F, u, v)
    if F.area % (u * v):
        return None
    g = gcd(u, v)
    a, b = sorted((u // g, v // g))
    split = _by_residue(F, g)
    if split is None:
        return None
    pieces = []
    squares = []
    for S in split:
        X, Y = _levels(S)
        if S.area % (u * v):
            return None
        if a == b:
            squares.extend(
                (x, y, t - x, z - y, g, g)
                for x, t, c in zip(X, X[1:], S.columns)
                for y, z in c
            )
            continue
        # Two turns may meet at a single pair of contour coordinates.
        m = 2 * len(X) * len(Y)
        R = 4 * (12 * m + 2)
        bound = 28 * R + 9
        x = Axis(X, g, a * b, bound)
        y = Axis(Y, g, a * b, bound)
        clipped = _mapped(S, x.lookup.__getitem__, y.lookup.__getitem__)
        try:
            contours(clipped, a, b)
        except ValueError:
            return None
        change = SideMap(clipped, a, b)
        pieces.append(Piece(S, g, a, b, x, y, change))
    return Reduction(F, u, v, tuple(pieces), tuple(squares))


def solve(F, u, v, *, max_cells=None):
    reduction = prepare(F, u, v)
    return None if reduction is None else reduction.solve(max_cells)
