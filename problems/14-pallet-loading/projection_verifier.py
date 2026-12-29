"""Completion of two sampled projections, with both multiplicities in binary.

A horizontal block (i, c, y, d) specifies d abutting short intervals
starting at y on each of c sampled columns starting with index i.
Vertical blocks interchange the axes. Every supplied slot must fit.

See Completing two projections of a pallet packing for the clipping,
interpolation and period reductions. The short neighborhoods used here
replace a general integer-programming step. Only the reduced neighborhoods
are enumerated. All input lengths, positions and counts are integers.
"""

from dataclasses import dataclass, field, replace
from itertools import combinations, pairwise

from cyclic import normalized


def verify_projections(A, B, a, b, n, p, t, horizontal, vertical):
    """Check an at-least-n certificate against the original five integers.

    Divide lengths by gcd(a, b), floor the board lengths and keep the
    original axis order. All projection data use these reduced units.
    Horizontal tiles have the longer side along the first axis. Sample
    columns in residue p and rows in residue t modulo the longer side.
    Each block and each block list must be a tuple or list. Multiplicities
    are positive. Indices and positions start at zero. When transposing
    the board, also interchange the two residues and the block lists.

    Invalid original inputs raise ValueError as in cyclic.normalized.
    False rejects this certificate only. Even surplus slots must fit.
    """
    W, H, u, v, n = normalized(A, B, a, b, n)
    short, long = sorted((u, v))
    return _check(W, H, short, long, long, p, t, horizontal, vertical, n)


def complete_projections(W, H, a, B, C, p, t, horizontal, vertical):
    """Decide feasibility alone in the supplied integer coordinates.

    Horizontal tiles measure B by a and vertical tiles a by C, with
    B, C >= a. There is no normalization or count threshold here.
    The samples have coordinates p + i*B and t + j*C, indexed from zero.
    A malformed description returns False. Empty lists are permitted.
    """
    return _check(W, H, a, B, C, p, t, horizontal, vertical, 0)


@dataclass(frozen=True)
class _Axis:
    length: int
    period: int
    residue: int
    blocks: tuple
    marks: tuple = ()
    retained: tuple = ()

    @property
    def count(self):
        return 1 + (self.length - 1 - self.residue) // self.period

    def at(self, i):
        return self.residue + i * self.period

    def first(self, x):
        """Least index whose sampled coordinate is at least x."""
        return -((self.residue - x) // self.period)

    def hits(self, i, c, x, end):
        k = max(i, self.first(x))
        return k < i + c and self.at(k) < end


def _blocks(data):
    if type(data) not in (list, tuple):
        return None
    for block in data:
        if (
            type(block) not in (list, tuple)
            or len(block) != 4
            or any(type(x) is not int for x in block)
        ):
            return None
    return tuple(tuple(block) for block in data)


def _valid(axis, other, a):
    if not 0 <= axis.residue < axis.period:
        return False
    if axis.length < axis.period and axis.blocks:
        return False
    for i, c, y, d in axis.blocks:
        if i < 0 or c <= 0 or i + c > axis.count or y < 0 or d <= 0 or y + d * a > other.length:
            return False
    for (i, c, y, d), (j, e, z, f) in combinations(axis.blocks, 2):
        if max(i, j) < min(i + c, j + e) and max(y, z) < min(y + d * a, z + f * a):
            return False
    return True


def _crossing(x, y, a):
    """An occupied sample intersection is forced by two independent hits."""
    return any(
        x.hits(i, c, u, u + e * a) and y.hits(j, k, v, v + d * a)
        for i, c, v, d in x.blocks
        for j, k, u, e in y.blocks
    )


def _mark(axis, other, a):
    marks = {-1, axis.count - 1}
    for i, c, _, _ in axis.blocks:
        marks.update((i - 1, i + c - 1))
    for _, _, x, d in other.blocks:
        for endpoint in (x, x + d * a):
            k, offset = divmod(endpoint - axis.residue, axis.period)
            marks.add(k)
            if offset == 0:  # Closed marking at both adjacent strips.
                marks.add(k - 1)
    marks = tuple(sorted(i for i in marks if -1 <= i < axis.count))
    keep = {k for i in marks for k in (i, i + 1) if 0 <= k < axis.count}
    return replace(axis, marks=marks, retained=tuple(sorted(keep)))


def _shorten(axis, other, a):
    """Map cuts, walls and all opposite run endpoints. Marks stay fixed."""
    B, p = axis.period, axis.residue
    cuts = {0, 1, B, B - p, axis.length - axis.at(axis.count - 1)}
    for _, _, x, d in other.blocks:
        cuts.update(((x - p) % B, (x + d * a - p) % B))
    cuts = sorted(cuts)
    limit = 3 + (len(axis.retained) + 1) * (len(other.retained) * a + 1)
    image = {0: 0}
    for start, end in pairwise(cuts):
        size = end - start
        if size > limit:
            size = limit + (size - limit) % a
        image[end] = image[start] + size
    period = image[B]
    residue = period - image[B - p]

    def map_cut(x):
        i, z = divmod(x - p, B)
        return residue + i * period + image[z]

    blocks = []
    for j, c, x, d in other.blocks:
        start = map_cut(x)
        blocks.append((j, c, start, (map_cut(x + d * a) - start) // a))
    return (
        replace(axis, length=map_cut(axis.length), period=period, residue=residue),
        replace(other, blocks=tuple(blocks)),
    )


def _reduce(x, y, a):
    # A wall shorter than the period has no slots along that axis. Padding
    # cannot help the opposite slots, whose short coordinates are fixed.
    x = replace(x, length=max(x.length, x.period))
    y = replace(y, length=max(y.length, y.period))
    x, y = _mark(x, y, a), _mark(y, x, a)
    x, y = _shorten(x, y, a)
    y, x = _shorten(y, x, a)
    return x, y


def _windows(axis, pad):
    """Enlarge even the empty first strip, then join touching intervals."""
    out = []
    for k in axis.marks:
        lo = max(0, axis.at(k) - pad)
        hi = min(axis.length, axis.at(k + 1) + pad)
        if out and lo <= out[-1][1]:
            lo = out.pop()[0]
        out.append((lo, hi))
    return out


def _starts(axis, index, windows, a):
    starts = set()
    for i, c, x, d in axis.blocks:
        if i <= index < i + c:
            for lo, hi in windows:
                first = max(0, (lo - x) // a)
                stop = min(d, -((x - hi) // a))
                # The window width in units of a is polynomial after resizing.
                starts.update(x + k * a for k in range(first, stop))
    return sorted(starts)


@dataclass(eq=False)
class _Slot:
    start: int
    low: int
    high: int
    after: list = field(default_factory=list)
    tests: dict = field(default_factory=dict)


def _slot(axis, other, sample, start, a):
    low = max(1, axis.period - sample)
    high = min(axis.period, axis.length - sample)
    # At most one opposite sample occurs in [start, start+a). It need
    # not be retained. Use the full support of every block active there.
    j = other.first(start)
    if other.at(j) < start + a:
        for k, c, x, d in other.blocks:
            if k <= j < k + c:
                end = x + d * a
                if end <= sample:
                    low = max(low, end + axis.period - sample)
                elif x > sample:
                    high = min(high, x - sample)
                else:
                    return _Slot(start, 1, 0)
    return _Slot(start, low, high)


def _join(earlier, later, a):
    """All overlaps of disjoint short intervals on consecutive lines."""
    i = j = 0
    while i < len(earlier) and j < len(later):
        u, v = earlier[i], later[j]
        if abs(u.start - v.start) < a:
            u.after.append(v)
            v.low = max(v.low, u.low)
        if u.start <= v.start:
            i += 1
        if v.start <= u.start:
            j += 1


def _layers(axis, other, a):
    # Write h for the number of retained lines along this axis.
    # A path in the order graph has at most h vertices. Its overlapping
    # short intervals span at most h*a. A path leaving these windows lies
    # wholly in a string of unmarked strips. Copy the path to the first
    # sample of that string. The same runs cover that sample, so the copies
    # overlap and their unary bounds are at least as strong. No violation
    # escapes the windows. Only slots meeting actual marks need keep their
    # assigned values when extending a solution to all retained indices.
    windows = _windows(other, len(axis.retained) * a)
    layers = []
    for i in axis.retained:
        p = axis.at(i)
        slots = [_slot(axis, other, p, start, a) for start in _starts(axis, i, windows, a)]
        if layers:
            _join(layers[-1][1], slots, a)
        layers.append((p, slots))  # Keep empty layers too.
    for _, slots in reversed(layers):
        for u in slots:
            for v in u.after:
                u.high = min(u.high, v.high)
            if u.low > u.high:
                return None
    return layers


class _Formula:
    """Even literal numbers are positive. Toggle the low bit to negate."""

    def __init__(self):
        self.edges = [[], [0]]  # Literal 0 is true, literal 1 false.

    def imply(self, u, v):
        self.edges[u].append(v)
        self.edges[v ^ 1].append(u ^ 1)

    def at_least(self, slot, h):
        if h <= slot.low:
            return 0
        if h > slot.high:
            return 1
        if h not in slot.tests:
            slot.tests[h] = len(self.edges)
            self.edges.extend(([], []))
        return slot.tests[h]

    def avoid(self, slot, p, period, x, a):
        """Miss [x,x+a) with [p-period+offset,p+offset)."""
        if x + a <= p:
            return self.at_least(slot, x + a - p + period)
        if x > p:
            return self.at_least(slot, x - p + 1) ^ 1
        return 1

    def order(self, layers):
        # Use a slot's largest true threshold, defaulting to its lower
        # bound. Lower bounds were propagated already. Forward every other
        # possible value to its successors before processing their tests.
        for _, slots in layers:
            for u in slots:
                previous = 0
                for h in sorted(u.tests):
                    atom = u.tests[h]
                    if previous:
                        self.imply(atom, previous)
                    previous = atom
                    for v in u.after:
                        if h > v.low:
                            self.imply(atom, self.at_least(v, h))

    def satisfiable(self):
        """Iterative strongly connected components of the implication graph."""
        edges = self.edges
        seen = bytearray(len(edges))
        finish = []
        for root in range(len(edges)):
            if seen[root]:
                continue
            stack = [root]
            while stack:
                u = stack.pop()
                if u < 0:
                    finish.append(~u)
                elif not seen[u]:
                    seen[u] = 1
                    stack.append(~u)
                    stack.extend(v for v in edges[u] if not seen[v])
        components = [-1] * len(edges)
        for root in reversed(finish):
            if components[root] != -1:
                continue
            stack = [root]
            while stack:
                u = stack.pop()
                if components[u] != -1:
                    continue
                if components[u ^ 1] == root:
                    return False
                components[u] = root
                # Each edge has its contrapositive, giving the reverse
                # neighbors without storing a second graph.
                stack.extend(v ^ 1 for v in edges[u ^ 1] if components[v ^ 1] == -1)
        return True


def _mixed(horizontal, vertical, a, B, C):
    formula = _Formula()
    for p, h in horizontal:
        if not h:
            continue
        for t, v in vertical:
            if not v:
                continue
            # All possible long spans lie strictly between the neighboring
            # samples. Discard pairs already separated by the unary bounds.
            nearby_h = [u for u in h if u.start < t + C and t - C + 1 < u.start + a]
            nearby_v = [w for w in v if w.start < p + B and p - B + 1 < w.start + a]
            for u in nearby_h:
                for w in nearby_v:
                    if (
                        w.start >= p + u.high
                        or w.start + a <= p - B + u.low
                        or u.start >= t + w.high
                        or u.start + a <= t - C + w.low
                    ):
                        continue
                    x = formula.avoid(u, p, B, w.start, a)
                    y = formula.avoid(w, t, C, u.start, a)
                    if x == y == 1:
                        return False
                    formula.imply(x ^ 1, y)
    formula.order(horizontal)
    formula.order(vertical)
    return formula.satisfiable()


def _check(W, H, a, B, C, p, t, horizontal, vertical, minimum):
    if (
        any(type(z) is not int for z in (W, H, a, B, C, p, t))
        or min(W, H, a) < 1
        or a > min(B, C)
    ):
        return False
    h, v = _blocks(horizontal), _blocks(vertical)
    if h is None or v is None:
        return False
    x, y = _Axis(W, B, p, h), _Axis(H, C, t, v)
    if not _valid(x, y, a) or not _valid(y, x, a):
        return False
    # Resizing can change both counts. Test the original products once.
    nh = sum(c * d for _, c, _, d in h)
    nv = sum(c * d for _, c, _, d in v)
    if nh + nv < minimum or a * (B * nh + C * nv) > W * H or _crossing(x, y, a):
        return False
    x, y = _reduce(x, y, a)
    horizontal = _layers(x, y, a)
    if horizontal is None:
        return False
    vertical = _layers(y, x, a)
    if vertical is None:
        return False
    return _mixed(horizontal, vertical, a, x.period, y.period)
