"""Phase transfers when both walls are multiples of the long tile side.

See long-multiples.tex, horizontal-ranks.tex, successive-crossings.tex,
paired-crossings.tex, staggered-grids.tex and mixed-vacancies.tex.
Tile coordinates are in normalized units, with the original pallet axes. Tile indices start at zero.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized
from one_change import bounds as one_change
from paired_crossings import Pair, applies as pair_applies
from staggered_grids import Enlarged, Staggered, can_enlarge


def _single(i, x, y, w, h, columns):
    row, col = divmod(i, columns)
    return Grid(x+col*w, y+row*h, w, h, 1, 1)


@dataclass(frozen=True)
class _Stair:
    """Three grids per step and five per return to an earlier column."""
    a: int
    d: int
    s: int
    t: int
    k: int

    @property
    def m(self):
        return self.s*self.t//self.a

    @property
    def returns(self):
        if self.m == self.k:
            return 0
        return (self.m-2)//(self.k-1)

    @property
    def height(self):
        return (self.t+1+self.returns*self.a)*(self.d*self.a+1)-1

    @property
    def count(self):
        a, d, k = self.a, self.d, self.k
        b = d*a+1
        return ((self.t+1)*(k*b+self.s*d)
                + self.returns*(k*a+self.s)*b+self.m-k)

    def read(self, i):
        a, d, s, t, k = self.a, self.d, self.s, self.t, self.k
        b = d*a+1
        stride = k*b+s*d
        if i < (t+1)*stride:
            step, r = divmod(i, stride)
            consumed = min(step*d*s, self.m*b)
            laps = 0 if consumed <= k*b else 1+(consumed-k*b-1)//((k-1)*b)
            off = min(self.m-k, laps*(k-1))
            left = consumed-off*b
            y = (step+laps*a)*b
            if r < left:
                return Grid(r*a, y-1, a, b, 1, 1)
            if r < left+s*d:
                return _single(r-left, left*a, y, b, a, s)
            return Grid((r-s*d)*a+s*b, y, a, b, 1, 1)

        # Return j has (ka+s)b plus gain tiles. Only the last return
        # can have gain smaller than k-1.
        j, r = divmod(i-(t+1)*stride, (k*a+s)*b+k-1)
        off = j*(k-1)
        gain = min(k-1, self.m-k-off)
        step = (k+off)*b//(d*s)
        left = step*d*s-off*b
        y = (step+j*a+1)*b-1
        x0 = (left-gain*b)*a
        x1 = x0+s*b
        x2 = left*a+s*b
        for x, h, w, length, cols, rows in (
                (0, y, a, b, left-gain*b, a),
                (x0, y, b, a, s, b),
                (x1, y, b, a, gain*a, b-d),
                (x1, y+(b-d)*a, a, b, gain*b, 1),
                (x2, y+1, a, b, k*b-left, a)):
            if r < rows*cols:
                return _single(r, x, h, w, length, cols)
            r -= rows*cols
        raise ArithmeticError("missing return tile")


# Each tuple in a word is a run of columns. E and L denote vertical
# tiles starting at a marker or one unit later. Horizontal groups are
# 0 (right), 1 (left), 2 (the group moving backward in phase).
def _early(n):
    return ("E", n)


def _late(n):
    return ("L", n)


@dataclass(frozen=True)
class _Wave:
    a: int
    d: int
    s: int
    t: int

    @property
    def u(self):
        return self.a-self.t

    @property
    def b(self):
        return self.d*self.a+1

    @property
    def M(self):
        return self.s*self.t//self.a+1

    @property
    def n(self):
        return self.d*self.M+1

    @property
    def gap(self):
        return self.d-self.u+1

    @property
    def widths(self):
        w = self.s-self.M
        return ((w+1)//2, w//2, self.M)

    @property
    def extra(self):
        j = self.u-2
        return self.need(j, 1-j%2) > 0

    @property
    def last(self):
        return (self.u-1)*(self.a-1)+self.a*self.extra

    @property
    def before(self):
        return self.a-1

    @property
    def height(self):
        return self.mark(self.last)+1+(self.a-1)*self.b

    @property
    def count(self):
        return (self.height*(self.a+self.s)-1)//self.a

    def quota(self, j, side):
        """Late columns supplied to this side by the first j backward moves."""
        visits = (j+1-side)//2
        return visits*self.n+(self.gap if not side and visits else 0)

    def progress(self, j, side):
        """Total phase advances before move j in the alternating schedule."""
        width = self.widths[side]
        return min(self.t, self.quota(j, side)//(self.d*width)) if width else 0

    def need(self, j, side):
        return self.widths[side]*self.d*(self.t-self.progress(j, side))

    def residue(self, j, side):
        return self.quota(j, side)-self.widths[side]*self.d*self.progress(j, side)

    def mark(self, i):
        return (self.before+i)*self.b

    def state(self, i):
        """Word after marker i, backward move count, two forward counts."""
        a, b, t, d, u, n = self.a, self.b, self.t, self.d, self.u, self.n
        widths = self.widths
        if i < 0:
            return [(1, widths[1]), _early(b), (2, self.M), (0, widths[0])], 0, (0, 0)
        j = min(i//(a-1), u-2)
        offset = i-j*(a-1)
        # Reflect the description on alternate steps. In local coordinates
        # r always receives the new late columns from the backward move.
        r, left = j%2, 1-j%2
        rr, rl = self.residue(j, r), self.residue(j, left)
        A, R, C = (2, self.M), (r, widths[r]), (left, widths[left])
        phase = [self.progress(j, k) for k in (0, 1)]

        def answer(word, back=j+1):
            return (word if r == 0 else word[::-1]), back, tuple(phase)

        step = self.quota(j+1, r)-self.quota(j, r)
        v = b-rl-rr-step
        if i >= self.last:
            phase = [t, t]
            if self.extra:
                return answer([_late(rl), C, A, _late(n), R, _late(rr+v)], u)
            return answer([_late(rl), C, _late(n), A, R,
                           _late(rr+step-self.need(j, r))], u)

        if j == u-2 and self.extra:
            # The last forward moves are needed on both sides or on the
            # opposite side alone. Use one more circuit of the phases.
            z, y = self.need(j, left), self.need(j, r)
            if offset < a-1:
                if offset < j+phase[r]:
                    return answer([_late(rl), C, _early(v), A, _late(n), R, _late(rr)])
                old = phase[r]
                phase[r] = min(t, offset-j)
                used = (phase[r]-old)*d*widths[r]
                return answer([_late(rl), C, _early(v), A, _late(z), _early(used),
                               R, _late(rr+n-z-used)])
            phase[r] = t
            offset -= a-1
            if offset == 0:
                return answer([_late(rl), C, _early(v), _late(z), A, _early(y), R, _late(rr+v)])
            if offset < u+phase[left]:
                return answer([_late(rl), C, _early(v), _late(z), _early(y), A, R, _late(rr+v)])
            old = phase[left]
            phase[left] = offset-u+1
            used = (phase[left]-old)*d*widths[left]
            return answer([_late(rl), _early(v+used), C, _late(z-used),
                           _early(y), A, R, _late(rr+v)])

        if offset < j+phase[r]:
            return answer([_late(rl), C, A, _early(v), _late(step), R, _late(rr)])
        old = phase[r]
        phase[r] = min(offset-j, self.progress(j+1, r))
        used = (phase[r]-old)*d*widths[r]
        return answer([_late(rl), C, A, _early(v+used), R, _late(rr+step-used)])

    def terminal(self, packet):
        return -self.u if packet == 2 else self.t

    def read(self, i):
        b, a = self.b, self.a
        vertical = (self.before+self.last+a-1)*b
        if i < vertical:
            layer, k = divmod(i, b)
            z = layer-self.before
            word, _, _ = self.state(z)
            x = 0
            for name, width in word:
                if name in ("E", "L"):
                    if k < width:
                        return Grid(x+k*a, self.mark(z)+int(name == "L"), a, b, 1, 1)
                    k -= width
                    x += width*a
                else:
                    x += width*b
            raise ArithmeticError("missing vertical column")
        i -= vertical
        for packet, width in enumerate(self.widths):
            rows = (self.height-self.terminal(packet))//a
            if i >= width*rows:
                i -= width*rows
                continue
            line, k = divmod(i, width)
            # Last marker at which at most 'line' rows have begun
            # strictly below it. Count using the old signed shift.
            lo, hi = -1, self.last+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                _, moves, progress = self.state(mid-1)
                shift = -moves if packet == 2 else progress[packet]
                before = (self.mark(mid)-1-shift)//a+1
                if before <= line:
                    lo = mid
                else:
                    hi = mid
            word, moves, progress = self.state(lo)
            shift = -moves if packet == 2 else progress[packet]
            y = line*a+shift
            x = 0
            for name, length in word:
                if name == packet:
                    return Grid(x+k*b, y, b, a, 1, 1)
                x += length*(a if name in ("E", "L") else b)
        raise ArithmeticError("missing horizontal column")


@dataclass(frozen=True)
class _Three(_Wave):
    """The three backward moves with d >= 3, starting in the late state."""

    @property
    def M(self):
        return self.s-2

    @property
    def widths(self):
        return (1, 1, self.M)

    @property
    def extra(self):
        return False

    @property
    def before(self):
        return 1

    @property
    def last(self):
        return 3*(self.a-1)

    def mark(self, i):
        return (i+1)*self.b-1

    def state(self, i):
        a, d, t, n, b = self.a, self.d, self.t, self.n, self.b
        R, C, A = (0, 1), (1, 1), (2, self.M)
        p = self.M+1
        if i < a-1:
            y = min(p, max(0, i+1))
            return [C, _late(b-p*d), A, _early(y*d), R, _late((p-y)*d)], 0, (y, 0)
        if i < 2*(a-1):
            y = min(t, i-(a-1))
            return [_late(b-p*d+n-y*d), C, _early(d-1+y*d), A, R], 1, (p, y)
        z = b-p*d+n-t*d
        v = d*t+d-1-n
        h = i-2*(a-1)
        if h < p+1:
            return [_late(z), C, A, _early(v), _late(n), R], 2, (p, t)
        y = min(t, h-1)
        rem = n-d*(y-p)
        if i < self.last:
            return [_late(z), C, A, _early(v+d*(y-p)), R, _late(rem)], 2, (y, t)
        return [_late(z), C, _late(v+d*(y-p)), A, R, _late(rem)], 3, (t, t)


def _ceiling(x, y):
    return -(-x//y)


def _first_run(a, d, s, t):
    """Smallest admissible q in the two-supply construction, if one exists."""
    u = a-t
    if u < 4:
        return None
    M = s*t//a+1
    w = s-M
    f = w//2
    c, e = d*f, d*(w-f)
    b, n = d*a+1, d*M+1
    first = n+d-u+1
    # x = c*q is the amount used before the second backward move.
    lo = max(0, first+n-b, c*t-(u//2-1)*n)
    hi = min(c*t, first, first+((u-1)//2)*n-e*t)
    # Only the final check of each parity can be restrictive.
    for j in (u-3, u-2):
        if j < 2:
            continue
        A, B = ((j-1)//2)*n, first+(j//2)*n
        target = A+B+n-b
        for cost, need in ((c, target-e*t), (e, target-c*t)):
            if need > 0 and cost == 0:
                return None
        if target > e*t:
            lo = max(lo, c*_ceiling(target-e*t, c)-A)
        if target > c*t:
            hi = min(hi, B-e*_ceiling(target-c*t, e))
    q = _ceiling(lo, c) if c else 0
    return q if lo <= c*q <= hi else None


@dataclass(frozen=True)
class _Carry(_Wave):
    """Reserve late positions for the opposite side at the second move."""
    q: int

    @property
    def widths(self):
        w = self.s-self.M
        return (w//2, (w+1)//2, self.M)

    @property
    def z(self):
        return self.n+self.gap-self.q*self.d*self.widths[0]

    def quota(self, j, side):
        if j <= side:
            return 0
        return super().quota(j, side)+(self.z if side else -self.z)

    def state(self, i):
        if i >= self.a-1:
            return super().state(i)
        f, g, m = self.widths
        C, A, R = (1, g), (2, m), (0, f)
        supply = self.n+self.gap
        tail = self.b-supply
        if i < 0:
            return [C, _early(supply), A, R, _early(tail)], 0, (0, 0)
        if i <= self.q:
            used = i*self.d*f
            return [C, A, _late(self.z), _early(used), R,
                    _late(supply-self.z-used), _early(tail)], 1, (i, 0)
        return [C, A, _late(self.z), _early(self.b-self.z), R], 1, (self.q, 0)


@dataclass(frozen=True)
class _Five(_Three):
    """A shifted entrance. At short side 39 the right rank advances by 73."""

    @property
    def M(self):
        return self.s-(3 if self.a == 39 else 4)

    @property
    def widths(self):
        return (1 if self.a == 39 else 2), 2, self.M

    @property
    def last(self):
        return 5*(self.a-1)

    def terminal(self, packet):
        if self.a == 39 and packet == 0:
            return self.a+self.t
        return super().terminal(packet)

    def state(self, i):
        A, R, C = (2, self.M), (0, self.widths[0]), (1, 2)
        d, n = self.d, self.n
        E, L = _early, _late
        j, k = divmod(i, self.a-1)
        if self.a == 39:
            if i < 0:
                return [L(2*d+1), C, A, R, L(37*d)], 0, (0, 0)
            if j == 0:
                p = min(37, k+1)
                return [L(1), C, A, E(d*(2+p)), R, L(d*(37-p))], 0, (p, 1)
            if j == 1:
                if k == 0:
                    return [L(1), C, L(n), E(1), A, E(11*d-2), R], 1, (37, 1)
                q = min(15, k)
                x = 2*d*(q-1)
                return [L(n+1-x), C, E(1+x), A, E(11*d-2), R], 1, (37, q)
            if j == 2:
                # The right rank advances when A moves back. It then
                # advances left 17 times and crosses the early tail.
                p = min(55, 38+k)
                x = d*(p-38)
                tail = E(12*d-2+x)
                pair = [R, tail] if k <= 17 else [tail, R]
                return [L(2), C, A, L(27*d+1-x), *pair], 2, (p, 15)
            if j == 3:
                if k < 17:
                    return [L(2), C, L(38*d+2), E(d-3), A, R], 3, (55, 15)
                q = min(34, k-2)
                x = 2*d*(q-15)
                return [L(38*d+4-x), C, E(d-3+x), A, R], 3, (55, q)
            if j == 4:
                if k < 19:
                    return [L(4), C, A, E(11*d-4), L(n), R], 4, (55, 34)
                p = min(73, 55+k-19)
                x = d*(p-55)
                return [L(4), C, A, E(11*d-4+x), R, L(n-x)], 4, (p, 34)
            return [L(4), C, L(29*d-4), A, R, L(10*d+1)], 5, (73, 34)

        if i < 0:
            return [L(12*d+1), C, A, R, L(22*d)], 0, (0, 0)
        if j == 0:
            p = min(11, k+1)
            return [L(10*d+1), C, A, E(2*d*(1+p)), R, L(2*d*(11-p))], 0, (p, 1)
        if j == 1:
            if k == 0:
                return [L(10*d+1), C, L(n), E(d-1), A, R], 1, (11, 1)
            q = min(17, k)
            x = 2*d*(q-1)
            return [L(33*d+2-x), C, E(d-1+x), A, R], 1, (11, q)
        if j == 2:
            if k < 12:
                return [L(d+2), C, A, E(10*d-2), L(n), R], 2, (11, 17)
            p = min(22, k-1)
            x = 2*d*(p-11)
            return [L(d+2), C, A, E(10*d-2+x), R, L(n-x)], 2, (p, 17)
        if j == 3:
            if k < 19:
                return [L(d+2), C, L(n), E(9*d-3), A, R, L(d+1)], 3, (22, 17)
            q = min(29, k-2)
            x = 2*d*(q-17)
            return [L(24*d+3-x), C, E(9*d-3+x), A, R, L(d+1)], 3, (22, q)
        if j == 4:
            if k < 25:
                return [L(3), C, A, E(10*d-4), L(n), R, L(d+1)], 4, (22, 29)
            p = min(29, k-3)
            x = 2*d*(p-22)
            return [L(3), C, A, E(10*d-4+x), R, L(24*d+2-x)], 4, (p, 29)
        return [L(3), C, L(24*d-4), A, R, L(10*d+2)], 5, (29, 29)


@dataclass(frozen=True)
class _Seven(_Wave):
    """Seven backward moves, with left columns that rejoin after one advance."""

    @property
    def widths(self):
        # In order R, C1, A, C2. A is still the backward packet.
        return 2, 1, self.M, 2

    @property
    def extra(self):
        return False

    def state(self, i):
        g = (self.a-6)//7
        n, b, d, t = self.n, self.b, self.d, self.t
        A, R = (2, self.M), (0, 2)
        C1, C2 = (1, 1), (3, 2)
        first = n+self.gap
        x, mid = 4*g*d, (4*g+2)*d
        z = first-x
        l1, l2, l3 = ((6-g)*d-j for j in (4, 3, 1))
        v, r, h = 2*g*d+4, n-mid, 2*d+2
        j, off = divmod(i, self.a-1)
        E, L = _early, _late

        def word(parts, right, left):
            # left counts advances of individual columns, not of the group.
            p, ahead = divmod(left, 3)
            return parts, max(0, j+1), (right, p+ahead, 0, p)

        if i < 0:
            return word([C1, C2, E(first), A, R, E(b-first)], 0, 0)
        if j == 0:
            if off <= 2*g:
                used = 2*d*off
                return word([C1, C2, A, L(z), E(used), R, L(x-used),
                             E(b-first)], off, 0)
            return word([C1, C2, A, L(z), E(b-z), R], 2*g, 0)
        if j == 2:
            if off < j+2*g:
                return word([L(l1), C1, C2, A, E(v), L(n), R], 2*g, 9*g-5)
            p = min(4*g+1, off-j)
            used = 2*d*(p-2*g)
            return word([L(l1), C1, C2, A, E(v+used), R, L(n-used)], p, 9*g-5)
        if j == 4:
            p = max(4*g+1, off-j)
            used = 2*d*(p-4*g-1)
            part = [R, E(h+used)] if used else [E(h), R]
            return word([L(l2), C1, C2, A, L(n-used), *part, L(r)], p, 15*g-5)
        if j == 6:
            return word([L(l3), C1, C2, A, R, L(n+2*d+r)], t, 3*t)

        # The left columns advance after moves 1, 3 and 5. If C1 is
        # one phase ahead, only C2 crosses the new late positions first.
        initial, goal, saved, supply, reserve, tail, right = {
            1: (0, 9*g-5, 0, n+z, b-z-n, [A, R], 2*g),
            3: (9*g-5, 15*g-5, l1, n, 1, [A, E(h), R, L(r)], 4*g+1),
            5: (15*g-5, 3*t, l2, n+2*d+1, 1, [A, R, L(r)], t+1)
        }[j]
        p, ahead = divmod(initial, 3)
        if off < j+p:
            return word([L(saved), C1, C2, L(supply), E(reserve), *tail],
                        right, initial)
        if off == j+p:
            parts = [C1, L(supply), C2] if ahead else [L(supply), C1, C2]
            return word([L(saved), *parts, E(reserve), *tail], right, initial)
        end = min(goal, 3*(off-j))
        used = (end-initial)*d
        return word([L(saved+supply-used), C1, C2, E(reserve+used), *tail],
                    right, end)


def _pair_excludes(a, d, s, t, m):
    """Successive crossing bounds at l=u with unit remainder."""
    u, M, w = a-t, m+1, s-m-1
    if u < 5 or d >= m or d not in (u-1, u) or 2*M < a:
        return False
    if d == u and (3*M <= 2*a or 2*m < a):
        return False
    if (u, d, a, s) == (6, 5, 47, 39):
        return True  # The six-move equality argument uses the phase order.

    def ordinary(f):
        p = f//2+1 if d == u-1 else min(f, (f-1)//2+3)
        return _ceiling((f+p)*M-p*a+f, a-f-p)

    def shifted(f, c):
        p = (f+1)//2
        return _ceiling((f+p+c)*m-p*a+f-w, a-f-p-c-1)

    F, G = u//2, (u-1)//2
    if ordinary(F)+ordinary(G) <= w:
        return False
    return d == u-1 or shifted(F, 0)+shifted(G, 1) > w+1


def _rank_excludes(a, s, t, m):
    """Assume unit remainder, one period across, l=u<=m and d=u-1."""
    u, M = a-t, m+1
    f, g = u//2, (u-1)//2
    beta = 2*M-a+1
    if beta > 0 and s-M < _ceiling(f*beta, a-2*f)+_ceiling(g*beta, a-2*g):
        return True
    # Equality at the 34 by 137 tile size needs the separate order argument.
    return (a, s, t) == (34, 27, 29)


@dataclass(frozen=True)
class Plan:
    """Four core lengths, two period counts, a choice of construction and axes."""
    a: int
    d: int
    s: int
    t: int
    k: int
    periods: int
    mode: str
    transpose: bool

    def _core(self):
        """Return the indexed part and its width and height."""
        a, d, s, t = self.a, self.d, self.s, self.t
        b = d*a+1
        if self.mode == "staggered":
            step = Staggered(a, d, t, s, self.k)
            return step, step.width, step.height
        if self.mode == "enlarged":
            step = Enlarged(a, d, s, t)
            return step, step.width, step.height
        if self.mode == "stair":
            step = _Stair(a, d, s, t, min(s*t//a, self.k))
            return step, (step.k*a+s)*b, step.height
        if self.mode in ("backward", "three"):
            P = _Wave if self.mode == "backward" else _Three
            step = P(a, d, s, t)
            return step, (a+s)*b, step.height
        if self.mode in ("five", "seven"):
            schedule = _Five if self.mode == "five" else _Seven
            step = schedule(a, d, s, t)
            return step, (a+s)*b, step.height
        if self.mode == "paired":
            step = Pair(a, d, s, t)
            return step, (a+s)*b, step.height
        if self.mode == "carry":
            q = _first_run(a, d, s, t)
            if q is None:
                raise ValueError("inadmissible first run")
            step = _Carry(a, d, s, t, q)
            return step, (a+s)*b, step.height
        if self.mode == "period":
            return one_change((a+s)*b, (a+t)*b, a, b)[1], (a+s)*b, (a+t)*b
        raise ValueError("invalid construction")

    @property
    def count(self):
        a, b = self.a, self.d*self.a+1
        W = (self.k*a+self.s)*b
        H = (self.periods*a+self.t)*b
        obj, width, height = self._core()
        return obj.count+(W*H-width*height)//(a*b)

    def tile_at(self, i):
        a, b = self.a, self.d*self.a+1
        obj, width, height = self._core()
        if type(i) is not int or not 0 <= i < self.count:
            raise IndexError(i)
        if i < obj.count:
            g = obj.tile_at(i) if self.mode == "period" else obj.read(i)
        else:
            i -= obj.count
            above = ((self.periods*a+self.t)*b-height)//a*(width//b)
            if i < above:
                g = _single(i, 0, height, b, a, width//b)
            else:
                cols = ((self.k*a+self.s)*b-width)//a
                g = _single(i-above, width, 0, a, b, cols)
        return Grid(g.y, g.x, g.h, g.w, 1, 1) if self.transpose else g


def _possible(k, l, s, t, a, d, m):
    """Necessary conditions when all vacancies occur on one row sample.

    This test is used only in the unfilled unit-remainder cases.
    """
    if l == 1:
        return k >= m and d >= m
    if k == 1:
        u = a-t
        if l < u or d < u-1:
            return False
        if l == u and m >= u:
            if d == u-1 and _rank_excludes(a, s, t, m):
                return False
            if _pair_excludes(a, d, s, t, m):
                return False
    # Necessary conditions on horizontal ends and the columns counted at cuts.
    if l+t <= a-1:
        return ((d >= m and (k-1)*l+1 >= m)
                or (d >= m+a-s-t and k*l+1 >= m+a-s-t))
    return d >= min(m, m+a-s-t)


def bounds(A, B, u, v):
    """An upper bound and a canonical plan, or two None values off domain."""
    W, H, a, b, _ = normalized(A, B, u, v, 1)
    a, b = sorted((a, b))
    d, c = divmod(b, a)
    if c != 1 or W % b or H % b or min(W, H) < a*b:
        return None, None
    k, s = divmod(W//b, a)
    l, t = divmod(H//b, a)
    m, e = divmod(s*t, a)
    top = (W//b)*H//a
    plan = Plan(a, d, s, t, k, l, "period", False)
    if plan.count == top:
        return top, plan
    orders = ((k, l, s, t, False), (l, k, t, s, True))
    for K, L, S, T, flip in orders:
        if d*e >= m and (K-1)*L+1 >= m:
            return top, Plan(a, d, S, T, K, L, "stair", flip)
    if e == 1:
        for K, L, S, T, flip in orders:
            back = a-T
            if back <= m and L >= back and d >= back-1:
                if back == 3 and S == m+2 and d >= 3:
                    return top, Plan(a, d, S, T, K, L, "three", flip)
                if L >= back+_Wave(a, d, S, T).extra:
                    return top, Plan(a, d, S, T, K, L, "backward", flip)
                if back == 5 and d >= 5 and S == m+4 and a in (34, 39):
                    return top, Plan(a, d, S, T, K, L, "five", flip)
                if back == 7 and S == m+6 and 20 <= a <= 41 and a % 7 == 6:
                    return top, Plan(a, d, S, T, K, L, "seven", flip)
                if _first_run(a, d, S, T) is not None:
                    return top, Plan(a, d, S, T, K, L, "carry", flip)
                if pair_applies(a, d, S, T):
                    return top, Plan(a, d, S, T, K, L, "paired", flip)
        if not any(_possible(K, L, S, T, a, d, m) for K, L, S, T, _ in orders):
            top -= 1
    else:
        for K, L, S, T, flip in orders:
            if e and K >= L and m <= e*min(d, (K-1)*L+1):
                return top, Plan(a, d, S, T, K, L, "staggered", flip)
            if can_enlarge(a, d, S, T, e) and e*L >= a-T:
                return top, Plan(a, d, S, T, K, L, "enlarged", flip)
        if (e*b < min(s*t, (a-s)*(a-t)) or k == l == 1
                or any(K == 1 and e < a-S and e*L < m and e*L < a-T
                       for K, L, S, T, _ in orders)):
            top -= 1
    return top, plan


def verify(A, B, u, v, n, plan):
    """Verify against all five inputs without reading a tile or running a search."""
    normalized(A, B, u, v, n)
    if type(plan) is not Plan:
        return False
    fields = vars(plan)
    if fields.keys() != Plan.__annotations__.keys():
        return False
    if any(type(fields[key]) is not typ for key, typ in Plan.__annotations__.items()):
        return False
    return plan == bounds(A, B, u, v)[1] and n <= plan.count
