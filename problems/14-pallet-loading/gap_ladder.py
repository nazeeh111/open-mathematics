"""A compact schedule for synchronized exchanges on either axis.

The certificate contains a bounded number of integers, including the
number of repetitions. Only ladder_grids traverses those repetitions.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized, verify_grids
from distant import _compact
from gap_return import Steps, _bound, _data, _typed, _winner
from mixed_strip import SearchLimit
from signed_bands import Strip


@dataclass(frozen=True)
class Ladder:
    board: Strip
    steps: Steps
    beta: int
    flip: bool
    weight: int
    error: int
    lower: int
    upper: int

    @property
    def slots(self):
        return 3*self.steps.q+4

    def grid_at(self, i):
        """Indices start at zero. An empty grid is represented by None."""
        if type(i) is not int or not 0 <= i < self.slots:
            raise IndexError(i)
        t, s = self.board, self.steps
        a, b, W = t.a, t.b, t.W
        L, M = s.k*b-s.L, s.k*b
        jump, Q = self.weight*b, s.q
        P = jump-t.D
        if i < 3*Q:
            j, side = divmod(i, 3)
            x = (j+1)*jump
            if side == 0:
                g = Grid(0, M+j*L, b, a, x//b, L//a)
            elif side == 1:
                g = Grid(x-t.D, j*L, b, a, (W-x+t.D)//b, L//a)
            else:
                g = Grid(j*jump, j*L, a, b, P//a, s.k)
        else:
            base = Q*L+M
            rows = (s.height*b+s.cost)//a
            if i == 3*Q:
                g = Grid(Q*jump, Q*L, a, b, (W-Q*jump)//a, s.k)
            elif i == 3*Q+1:
                g = Grid(0, base, a, b, P//a, s.height)
            elif i == 3*Q+2:
                g = Grid(P, base, b, a, (W-P)//b, rows)
            else:
                g = Grid(0, base+rows*a, a, b, W//a, self.beta-s.k)
        if not g.columns or not g.rows:
            return None
        if self.flip:
            return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)
        return g


def ladder(A, B, u, v):
    """Return the better synchronized layout, or None outside its domain."""
    W, H, a, b, flip = _compact(A, B, u, v)
    candidates = []
    for w, h, turn in ((W, H, flip), (H, W, not flip)):
        data = _data(w, h, a, b)
        if not data:
            continue
        t, _, beta, s = data
        index = (t.D*pow(b, -1, a)-1) % a+1
        if t.Q <= index*s.q:
            continue
        r = (w-index*s.q*b) % a
        e = index*s.cost+s.k*r+(beta-s.k)*(w % a)
        n, rem = divmod(w*h-t.product-e*b, a*b)
        cap = _bound(t, beta, s, _winner(t, beta, s))
        if rem or e < cap or n <= 0:
            raise ArithmeticError("inconsistent ladder count")
        upper = (w*h-t.product-cap*b)//(a*b)
        candidates.append(Ladder(t, s, beta, turn, index, e, n, upper))
    return max(candidates, key=lambda p: (p.lower, -p.upper), default=None)


def verify_ladder(A, B, u, v, n, p):
    """Verify an arithmetic lower certificate on the original input."""
    normalized(A, B, u, v, n)
    return (_typed(p, Ladder) and _typed(p.board, Strip) and _typed(p.steps, Steps)
            and p == ladder(A, B, u, v) and n <= p.lower)


def ladder_grids(A, B, u, v, *, max_slots=20000):
    """Optional explicit replay for small schedules."""
    if max_slots is not None and (type(max_slots) is not int or max_slots < 0):
        raise ValueError("nonnegative slot limit or None required")
    p = ladder(A, B, u, v)
    if p is None:
        raise ValueError("outside the ladder construction")
    if max_slots is not None and p.slots > max_slots:
        raise SearchLimit("too many grids to materialize")
    grids = tuple(g for i in range(p.slots) if (g := p.grid_at(i)) is not None)
    if (sum(g.columns*g.rows for g in grids) != p.lower or
            not verify_grids(A, B, u, v, p.lower, grids)):
        raise ArithmeticError("geometry or count failed on the original input")
    return grids
