"""Exact width and sample thresholds for nine A packets and four B packets.

decide_unequal(W,H,a,b,n) uses original integer parameters and axes.
None means neither order of the walls meets the promise. A plan
contains exact thresholds for both sampling and geometric packing.
packet(i,j) reads a single original-scale grid for a certified count.
"""

from dataclasses import dataclass
from functools import lru_cache

from cyclic import Grid


_P, _Q, _R, _S = "0000", "5555", "9999", "5999"
_LEFT = (_P,)*5+(_Q, _Q, _S, _S, _Q, "0044", "3344", "0002")
_EIGHT = (_R,)*3+("4444", "4444", "0004", "0002", _P)
_WORDS = {
    1: (_P, _Q),
    2: (_P, _P, _Q, _S, _R),
    3: _EIGHT,
    7: _LEFT+(_R, _R, "7999", "4444", _R, _R),
    11: _LEFT+(_P, _P),  # the remaining lanes come by a half-turn
}
_REMAINDERS = ((), (1,), (2,), (3,), (2, 2), (2, 3), (3, 3),
               (7,), (3, 3, 2), (3, 3, 3), (7, 3))


def _run(codes):
    """Propagate the right offsets of a fixed block at a=5 and b=6.

    Each record stores (is B, preceding B count, left offset).
    The physical coordinates use the actual values of a and b.
    """
    last = [0]*69
    rows = []
    for code in codes:
        B = {int(i)+j for j, i in enumerate(code)}
        row, seen = [], 0
        for j in range(13):
            wide = j in B
            y = j*5+seen
            end = y+5+int(wide)
            offset = max(last[y:end])
            last[y:end] = [offset+int(wide)]*(end-y)
            row.append((wide, seen, offset))
            seen += wide
        rows.append(tuple(row))
    return tuple(rows)


@lru_cache(maxsize=6)
def _block(cost):
    if cost == -1:
        return _run(_EIGHT+(_P, _Q, _R))
    rows = _run(_WORDS[cost])
    if cost != 11:
        return rows
    other = tuple(tuple((B, 4-prior-int(B), 11-h-int(B))
                        for B, prior, h in reversed(row))
                  for row in reversed(rows))
    return rows+other


def _at(t, lane, job, shorten):
    if not (type(lane) is int and 0 <= lane < t
            and type(job) is int and 0 <= job < 13):
        raise IndexError("invalid lane or packet index")
    full, rem = divmod(t, 30)
    group, i = divmod(lane, 30)
    prev = group*11
    if group < full:
        B, count, h = _block(11)[i][job]
    elif shorten:
        B, count, h = _block(-1)[i][job]
        return B, count, h+prev, i == 10 and job == 9
    else:
        residual = (11*rem+29)//30
        costs = (11,) if residual == 11 else _REMAINDERS[residual]
        for cost in costs:
            rows = _block(cost)
            if i < len(rows):
                B, count, h = rows[i][job]
                break
            prev += cost
            i -= len(rows)
        else:
            raise ArithmeticError("block budget exhausted")
    return B, count, h+prev, False


@dataclass(frozen=True)
class Unequal:
    """Certified thresholds on axis 0 (width) or 1 (height).

    count is the number available from this particular plan. It need
    not be the optimum when the board exceeds the minimum width.
    """

    W: int
    H: int
    a: int
    b: int
    n: int
    q: int
    t: int
    axis: int

    @property
    def minimum(self):
        return self.t*self.q*self.b+(11*self.t+29)//30

    @property
    def sample_minimum(self):
        return self.t*self.q*self.b+(5*self.t+13)//14

    @property
    def fits(self):
        return (self.W, self.H)[self.axis] >= self.minimum

    @property
    def count(self):
        if self.fits:
            return self.n
        if self.t % 30 == 11 and (self.W, self.H)[self.axis] == self.minimum-1:
            return self.n-1
        return None

    def packet(self, lane, job):
        """One grid of the certified count. Both indices start at zero."""
        if self.count is None:
            raise ValueError("there is no layout in this plan")
        B, prior, h, remove = _at(self.t, lane, job, not self.fits)
        x = lane*self.q*self.b+h
        y = job*self.a+prior*(self.b-self.a)
        w, height = (self.a, self.b) if B else (self.b, self.a)
        size = self.q+int(B)-int(remove)
        if self.axis:
            return Grid(y, x, height, w, 1, size)
        return Grid(x, y, w, height, size, 1)


def decide_unequal(W, H, a, b, n):
    """Use the arithmetic promise and either board orientation."""
    if not all(type(x) is int and x > 0 for x in (W, H, a, b, n)):
        raise ValueError("expected five positive integers")
    a, b = sorted((a, b))
    if a == b:
        return None
    u = b-a
    q, r = divmod(a-1, u)
    if r or q < 9:
        return None
    t, r = divmod(n, 13*q+4)
    if r or (11*t+29)//30 > u+1:
        return None
    for axis, height in enumerate((H, W)):
        if height == 9*a+4*b:
            return Unequal(W, H, a, b, n, q, t, axis)
    return None
