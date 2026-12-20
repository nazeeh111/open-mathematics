"""Equality with the smaller residue product via forward and return moves.

Use coprime units after compaction.  This module concerns e=0.
The frame of a return schedule can be addressed by two binary searches.
"""
from dataclasses import dataclass

from band_geometry import Batch, Exchange, _swap_frame


@dataclass(frozen=True)
class Passes:
    beta: int
    m: int
    price: int
    allowance: int
    rho: int
    reverse: int
    capacity: int

    def possible(self, board):
        if self.reverse <= 0:
            return True
        if not self.capacity:
            return False
        return self.events(board) <= board.D*self.allowance

    def events(self, board):
        c, r = self.reverse, self.capacity
        return (board.a-self.rho)*((c+r-1)//r)


def passes(t, beta):
    """Return a complete equality test under the stated hypotheses."""
    a, b, m, s = t.a, t.b, t.S-beta, t.sign
    if not (0 < beta < a and 1 <= m <= a and t.D and t.F
            and t.D+t.F < b and t.error == 0):
        return None
    price = -s*b % a
    j, rem = divmod(t.F-m*price, a)
    if j < 0 or rem:
        return None
    rho = -s*t.W % a
    c, rem = divmod(beta*rho-m*t.D, a)
    if rem or c >= beta:
        raise ArithmeticError("inconsistent residual displacement")
    # If m*D < beta*rho, either m <= beta or D < a.
    # Every forward movement then uses at most min(m,beta) bands.
    cap = min(beta, max(0, m-2) if s < 0 else m)
    p = Passes(beta, m, price, j, rho, c, cap)
    if p.possible(t):
        if c > 0 and cap*price >= a:
            return None
    elif cap and min(beta, m)*price >= a:
        return None
    return p


def schedule(t, p):
    if not p.possible(t):
        raise ValueError("equality excluded")
    if p.reverse > 0:
        return ReturnSchedule(t, p)
    a, b, s = t.a, t.b, t.sign
    rows = (b+s*p.price)//a
    batches = [Batch(rows, p.m-1, s*t.D)] if p.m > 1 else []
    batches.append(Batch(rows+s*p.allowance, 1, s*t.D))
    return Exchange(t, p.beta, 1, 1, batches)


def _last(limit, value, prefix):
    """Last i in [0,limit) with prefix(i) <= value."""
    lo, hi = 0, limit
    while hi-lo > 1:
        i = (lo+hi)//2
        if prefix(i) <= value:
            lo = i
        else:
            hi = i
    return lo


class ReturnSchedule:
    """Passes with a positive number of backward packets."""
    replay = Exchange.replay

    def __init__(self, t, p):
        self.board = t
        self.data = p
        self.count = t.upper
        self.rows = (t.H-p.beta*t.b)//t.a
        self.size = (t.b+t.sign*p.price)//t.a
        self.initiate = int(t.sign < 0)
        self.length = t.a-p.rho
        self.events = p.events(t)
        self.total = (p.beta-p.reverse)*p.rho
        self.frames = self.events+self.total
        self.required = self.frames*160*t.a*t.b
        if self._prefix(t.D) != self.frames:
            raise ArithmeticError("inconsistent frame total")

    def _returned(self, events):
        """Number of individual backwards unit motions."""
        p = self.data
        n, rem = divmod(p.reverse, p.capacity)
        r = min(n*self.length, events)
        return r*p.capacity+(events-r)*rem

    def _events(self, layer):
        return min(self.events, self.data.allowance*layer)

    def _prefix(self, layer):
        i = self._events(layer)
        return layer*self.data.m+i+self._returned(i)

    def _cut(self, i):
        """Layer, returns completed, row prefix, width in rows, is a return."""
        p, t = self.data, self.board
        l = _last(t.D, i, self._prefix)
        start = self._events(l)
        stop = self._events(l+1)
        pos = i-self._prefix(l)
        if pos < self.initiate:
            return l, start, 0, self.size, False
        # Prefix width of lead and all event blocks up to event e.
        def steps(e):
            return self.initiate+e-start+self._returned(e)-self._returned(start)
        if pos < steps(stop):
            e = start+_last(stop-start, pos, lambda j: steps(start+j))
            index = pos-steps(e)
            top = (self.initiate+index)*self.size+t.sign*(e-start)
            r = self._returned(e+1)-self._returned(e)
            return l, e, top, (r*self.size-t.sign if index == r else self.size), index == r
        tail = pos-steps(stop)
        prefix = (self.initiate+tail)*self.size+t.sign*(stop-start)
        extra = p.allowance-(stop-start) if tail+1 == p.m-self.initiate else 0
        return l, stop, prefix, self.size+t.sign*extra, False

    def state(self, i):
        if type(i) is not int or not 0 <= i < self.frames:
            raise IndexError(i)
        t, p = self.board, self.data
        l, e, prefix, size, back = self._cut(i)
        old = t.sign*l
        delta = -t.sign if back else t.sign
        start = prefix-size if back else prefix
        if not (size > 0 and 0 <= start <= self.rows-size):
            raise ArithmeticError("row interval outside the stack")
        rows = []
        if start:
            rows.append((start, old+t.sign))
        focus = len(rows)
        rows.append((size, old+t.sign if back else old))
        if self.rows > start+size:
            rows.append((self.rows-start-size, old))

        def add(count, phase):
            if count:
                bands.append((count, phase))

        bands = []
        done, shift = divmod(i-e, p.rho)
        add(done, t.W)
        if not back:
            rank = len(bands)
        if shift or not back:
            add(1, -t.sign*shift)
            done += 1
        add(p.beta-p.reverse-done, 0)
        n, shift = divmod(e, self.length)
        done = min(p.reverse, n*p.capacity)
        add(done, t.W)
        if back:
            rank = len(bands)
        if shift or back:
            r = min(p.capacity, p.reverse-done)
            add(r, t.sign*shift)
            done += r
        add(p.reverse-done, 0)
        if any(n <= 0 for n, _ in bands) or sum(n for n, _ in bands) != p.beta:
            raise ArithmeticError("invalid packet sizes")
        return rows, bands, (focus, rank, delta)

    def frame(self, i):
        if self.board.W < self.required:
            raise ValueError("insufficient width")
        a, b = self.board.a, self.board.b
        width = 160*a*b
        last = i == self.frames-1
        stop = self.board.W if last else (i+1)*width
        return tuple(_swap_frame(a, b, i*width, stop, last, *self.state(i)))


class Traversals:
    """Spend e units of b by sending one group around the full period.

    Each of the first e moves charges precisely b when the unit price
    is one. The following m moves send all rows to the final phase.
    """
    replay = Exchange.replay

    def __init__(self, t, beta, e):
        a, b, s = t.a, t.b, t.sign
        self.board, self.beta, self.pre = t, beta, e
        self.m = t.S-beta
        self.rows = (t.H-beta*b)//a
        self.size = (b+s)//a
        self.rho = -s*t.W % a
        self.extra = e*b+self.m*t.D-beta*self.rho
        if (min(t.D, t.F, e, self.m, beta) <= 0 or -s*b % a != 1
                or self.rows < self.size or self.extra < 0 or self.extra % a
                or t.F < self.m or (e-t.error) % a):
            raise ValueError("incompatible full traversals")
        self.count = (t.W*t.H-t.product-e*b)//(a*b)
        self.targets = beta if self.rho else 1
        self.frames = e+self.m+self.targets
        self.required = 160*a*b*self.frames

    def _prefix(self, i):
        return min(i, self.pre)*self.board.b+max(i-self.pre, 0)*self.board.D

    def _index(self, w):
        # Number of fully consumed demands, counting only positive entries.
        if not self.rho:
            return int(w >= self.extra)
        return max(0, (w-self.extra)//self.rho)

    def _amount(self, j):
        return j*self.rho+(self.extra if j else 0)

    def _start(self, i):
        return i+self._index(self._prefix(i))

    def state(self, frame):
        if type(frame) is not int or not 0 <= frame < self.frames:
            raise IndexError(frame)
        t = self.board
        i = _last(self.pre+self.m, frame, self._start)
        start, end = self._prefix(i), self._prefix(i+1)
        j = self._index(start)+frame-self._start(i)
        x = min(end, max(start, self._amount(j)))
        y = min(end, self._amount(j+1))
        done = self._index(x)
        rows = []
        pos = max(0, i-self.pre)*self.size
        if pos:
            rows.append((pos, t.W))
        mid = len(rows)
        size = self.rows-pos if i == self.pre+self.m-1 else self.size
        rows.append((size, t.sign*(x-start)))
        if pos+size < self.rows:
            rows.append((self.rows-pos-size, 0))
        cols = []
        if done:
            cols.append((done, t.W))
        rank = len(cols)
        if done < self.beta:
            cols.append((1, -t.sign*(x-self._amount(done))))
            if done+1 < self.beta:
                cols.append((self.beta-done-1, 0))
        return rows, cols, (mid, rank, t.sign*(y-x)) if y > x else None

    def frame(self, i):
        if self.board.W < self.required:
            raise ValueError("insufficient width")
        a, b = self.board.a, self.board.b
        width = 160*a*b
        last = i == self.frames-1
        stop = self.board.W if last else (i+1)*width
        return tuple(_swap_frame(a, b, i*width, stop, last, *self.state(i)))
