"""Construct a packing using two sizes of moving vertical packets.

The input dimensions here are compacted and in coprime units.  An
Exchange object stores at most four batches and two optional gaps.
One can address a frame by binary search, even if the number of frames
is exponential.  Only replay() materializes the whole layout.
"""
from dataclasses import dataclass

from band_walk import route
from cyclic import Grid, verify_grids
from mixed_strip import SearchLimit


@dataclass(frozen=True)
class Batch:
    rows: int           # horizontal rows in one copy
    copies: int
    shift: int          # signed horizontal displacement of each copy


@dataclass(frozen=True)
class Gap:
    start: int          # first batch
    stop: int           # one past last batch
    width: int          # nonnegative multiple of a
    fill: int           # number of vertical tiles stacked in the gap

    def contains(self, i):
        return self.start <= i < self.stop


_NONE = Gap(0, 0, 0, 0)


def _clamp(x, y):
    return min(max(x, 0), y)


def _swap_frame(a, b, left, right, last, rows, cols, focus=None):
    """Fill a frame with a list of adjacent exchanges, possibly empty.

    Entries give multiplicity and phase.  focus = (row, column, shift)
    designates one horizontal run and one packet of vertical bands.
    The intervals are in bottom-to-top order at both boundaries.
    """
    n = len(rows)
    sizes = [s for s, _ in (*rows, *cols)]
    widths = [b]*n+[a]*len(cols)
    heights = [a]*n+[b]*len(cols)
    low = []
    floor = 0
    for s, h in zip(sizes, heights):
        low.append(floor)
        floor += s*h
    x = [left+p%w for (_, p), w in zip((*rows, *cols), widths)]
    boxes = []

    def emit(j, end):
        l = x[j]
        w = widths[j]
        if end < l or (end-l) % w:
            raise ArithmeticError("incompatible cut")
        if l != end:
            boxes.append(Grid(l, low[j], w, heights[j], (end-l)//w, sizes[j]))

    if focus is not None:
        h, v, delta = focus
        path = [(i, n+j) for i in range(n-1, h, -1) for j in range(len(cols))]
        path.extend((h, n+j) for j in range(v+1))
        unit = a*b
        inverse = pow(b, -1, a)
        for l, (i, j) in enumerate((*path, *reversed(path)), 1):
            shift = delta if l == len(path) else 0
            start = left+2*unit*l
            end = start+(x[i]-start) % b
            end += b*((x[j]-shift-end)*inverse % a)
            emit(i, end)
            emit(j, end+shift)
            x[i], x[j] = end+shift, end
            u, w = sizes[i]*a, sizes[j]*b
            if l <= len(path):
                if low[i]+u != low[j] or shift*(u-w) < 0:
                    raise ArithmeticError("illegal upward exchange")
                low[i] += w
                low[j] -= u
            else:
                if low[j]+w != low[i]:
                    raise ArithmeticError("illegal return exchange")
                low[i] -= w
                low[j] += u
    for j, w in enumerate(widths):
        emit(j, right if last else right+x[j] % w)
    return boxes


class Exchange:
    """Indexed grids for a prescribed sequence of row displacements.

    A negative shift uses k vertical bands and a positive shift uses r.
    Both sizes must be in [1,beta], even if one sign is unused.
    """
    def __init__(self, board, beta, k, r, batches, opening=_NONE, closing=_NONE):
        self.board, self.beta = board, beta
        batches = self.batches = tuple(batches)
        self.opening, self.closing = opening, closing
        a, b, W = board.a, board.b, board.W
        if not 1 <= len(self.batches) <= 4 or not 1 <= max(k, r) <= beta or min(k, r) < 1:
            raise ValueError("invalid batch or packet count")
        if (sum(g.rows*g.copies*a for g in batches)+beta*b != board.H
                or any(min(g.rows, g.copies) <= 0 or abs(g.shift) > b for g in batches)):
            raise ValueError("invalid row partition")
        waste = 0
        for gap in (opening, closing):
            if not (0 <= gap.start <= gap.stop <= len(batches)
                    and 0 <= gap.width and gap.width % a == 0 and gap.fill >= 0):
                raise ValueError("invalid gap")
            available = sum(g.rows*g.copies*a for g in batches[gap.start:gap.stop])
            if available < gap.fill*b:
                raise ValueError("gap filler too high")
            waste += (available-gap.fill*b)*gap.width
        self.phase = [opening.width if opening.contains(j) else 0 for j in range(len(batches))]
        N = P = 0
        self.offset = []
        self.copies = 0
        for j, g in enumerate(batches):
            extra = closing.width if closing.contains(j) else 0
            rec = g.rows*a-(k if g.shift < 0 else r)*b
            if g.shift*rec < 0 or (self.phase[j]+g.shift+extra-W) % b:
                raise ValueError("invalid displacement")
            waste += g.copies*g.shift*rec
            self.offset.append(N if g.shift < 0 else P)
            if g.shift < 0:
                N -= g.shift*g.copies
            else:
                P += g.shift*g.copies
            if g.shift:
                self.copies += g.copies
        self.walk = route(a, beta, k, r, N, P, W % a)
        if self.walk is None:
            raise ValueError("no terminal phase assignment")
        self.count, rem = divmod(W*board.H-waste, a*b)
        if rem:
            raise ArithmeticError("invalid loss residue")
        self.middle = self.walk.turns+self.copies
        self.frame_width = 160*a*b
        self.frames = self.middle+2

        def room(gap):
            return (gap.width//(a*b)+2)*a*b

        self.left = room(opening)
        self.required = self.left+self.middle*self.frame_width+room(closing)

    def _done(self, j, N, P):
        g = self.batches[j]
        amount = (N if g.shift < 0 else P)-self.offset[j]
        if not g.shift:
            return 0, 0
        return divmod(_clamp(amount, abs(g.shift)*g.copies), abs(g.shift))

    def _start(self, i):
        """Reserve an extra frame per turn, including ties at a copy end."""
        N, P = self.walk.turn(i)[:2]
        return i+sum(self._done(j, N, P)[0] for j in range(len(self.batches)))

    def _locate(self, frame):
        lo, hi = 0, self.walk.turns
        while hi-lo > 1:
            mid = (lo+hi)//2
            if self._start(mid) <= frame:
                lo = mid
            else:
                hi = mid
        N, P, begin, extent, delta, cut, phase = self.walk.turn(lo)
        rank = frame-self._start(lo)
        # Find the rank-th unfinished copy of this sign, or the
        # inactive slot when the intersection ends on a boundary.
        used = abs(delta)
        for j, g in enumerate(self.batches):
            if g.shift*delta >= 0:
                continue
            done, _ = self._done(j, N, P)
            if rank >= g.copies-done:
                rank -= g.copies-done
                continue
            width = abs(g.shift)
            offset = self.offset[j]+(done+rank)*width
            used = min(abs(delta), max(0, offset-(N if delta > 0 else P)))
            break
        N += used if delta > 0 else 0
        P += used if delta < 0 else 0
        direction = 1 if delta > 0 else -1
        # Split off the moving copy.  Each sign has at most one
        # partially shifted copy in the entire list.
        rows = []
        focus = None
        for j, g in enumerate(self.batches):
            done, partial = self._done(j, N, P)
            stay = g.copies-done
            sign = -1 if g.shift < 0 else 1
            w = self.phase[j]
            if done:
                rows.append((done*g.rows, w+g.shift))
            if stay and g.shift*delta < 0 and used < abs(delta) and focus is None:
                span = min(abs(delta)-used, abs(g.shift)-partial)
                focus = len(rows), -direction*span
                rows.append((g.rows, w+sign*partial))
                stay -= 1
            elif partial:
                rows.append((g.rows, w+sign*partial))
                stay -= 1
            if stay:
                rows.append((stay*g.rows, w))
        if (focus is None) != (used == abs(delta)):
            raise ArithmeticError("unassigned turn")
        cols = []
        boundaries = sorted({0, cut, begin, begin+extent, self.beta})
        for l, h in zip(boundaries, boundaries[1:]):
            w = phase if l < cut else 0
            if l == begin:
                idx = len(cols)
                w += direction*used
            cols.append((h-l, w))
        return rows, cols, None if focus is None else (focus[0], idx, focus[1])

    def _gap(self, first):
        a, b, W = self.board.a, self.board.b, self.board.W
        gap = self.opening if first else self.closing
        l, h = (0, self.left) if first else (self.left+self.middle*self.frame_width, W)
        boxes = []
        y = 0
        for j, g in enumerate(self.batches):
            w = 0 if first else self.phase[j]+g.shift
            size = g.rows*g.copies
            left = l+w % b
            if gap.contains(j):
                if j == gap.start and gap.width and gap.fill:
                    boxes.append(Grid(left, y, a, b, gap.width//a, gap.fill))
                left += gap.width
            right = h+left % b if first else h
            if right < left or (right-left) % b:
                raise ArithmeticError("invalid gap boundary")
            if right > left:
                boxes.append(Grid(left, y, b, a, (right-left)//b, size))
            y += size*a
        start = l if first else l+W % a
        boxes.append(Grid(start, y, a, b, (h-start)//a, self.beta))
        return boxes

    def frame(self, i):
        """Direct access to a bounded list of disjoint grids."""
        if type(i) is not int or not 0 <= i < self.frames:
            raise IndexError(i)
        if self.required > self.board.W:
            raise ValueError("insufficient width")
        if i == 0 or i == self.frames-1:
            return tuple(self._gap(i == 0))
        left = self.left+(i-1)*self.frame_width
        return tuple(_swap_frame(self.board.a, self.board.b,
                                 left, left+self.frame_width, False, *self._locate(i-1)))

    def replay(self, A, B, u, v, flip, max_grids=20000):
        """Explicit check against the original statement for small certificates."""
        if max_grids is not None and (type(max_grids) is not int or max_grids < 0):
            raise ValueError("nonnegative grid limit required")
        out = []
        for i in range(self.frames):
            gs = self.frame(i)
            if max_grids is not None and len(gs)+len(out) > max_grids:
                raise SearchLimit("too many grids")
            if flip:
                gs = (Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in gs)
            out.extend(gs)
        if (sum(g.columns*g.rows for g in out) != self.count
                or not verify_grids(A, B, u, v, self.count, out)):
            raise ArithmeticError("count or geometry mismatch")
        return tuple(out)
