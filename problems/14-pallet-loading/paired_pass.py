"""Equality for horizontal height strictly between two and three long sides."""
from dataclasses import dataclass

from band_geometry import Batch, Exchange, _swap_frame
from band_walk import route
from per_pass import Passes, schedule, _last
from signed_bands import Strip


@dataclass(frozen=True)
class Target:
    """All distances here are in the vertical direction -s modulo a."""
    board: Strip
    beta: int
    alpha: int
    m: int
    ell: int
    j: int
    rho: int
    c: int

    @property
    def p(self):
        return self.beta-self.c

    @property
    def y(self):
        return self.board.a-self.rho

    @property
    def returns(self):
        return max(0, self.c*self.y)

    @property
    def singles(self):
        return self.m*self.board.D+self.returns-2*self.pairs

    @property
    def pairs(self):
        return max(0, self.returns-self.j*self.board.D)

    @property
    def limit(self):
        return self.rho*(self.p//2)+self.y*(max(0, -self.c)//2)

    def kind(self):
        """Return an exact equality decision for the specified sign."""
        a, D, m = self.board.a, self.board.D, self.m
        if self.j < 0 and (m == 2 or self.j == -2 or 2*self.ell < a):
            if m > self.beta:
                return None
            f, b = (D, 0) if m == 3 else (0, D)
            walk = route(a, self.beta, m, m, f, b, self.board.W % a)
            return 'whole' if walk else None
        if self.j >= 0:
            size = 2 if m == 2 and 2*self.ell < a else 1
            if self.c <= 0 or self.y*((self.c+size-1)//size) <= D*self.j:
                return 'ordinary'
            if 2*self.ell < a:
                return None
        capacity = self.j+2 if m == 3 else 2*(self.j+1)
        if self.returns > D*capacity or self.pairs > self.limit:
            return None
        return 'pairs'


def target(W, H, a, b, s):
    """Take compacted dimensions and coprime sizes. Require e=0 admissible."""
    if not (4 <= a < b <= min(W, H) and s in (-1, 1)):
        return None
    t = Strip(W, H, a, b, s)
    alpha = H*pow(a, -1, b) % b
    beta = (H-alpha*a)//b
    m, ell = t.S-beta, -s*b % a
    if (not 2 <= beta < a or not 2*b < alpha*a < 3*b
            or not t.D or t.D+t.F > b or t.error):
        return None
    rho = -s*W % a
    j, z = divmod(t.F-m*ell, a)
    c, x = divmod(beta*rho-m*t.D, a)
    if z or x or m != (3 if s < 0 else 2) or c >= beta:
        raise ArithmeticError("invalid parameters")
    return Target(t, beta, alpha, m, ell, j, rho, c)


@dataclass(frozen=True)
class Run:
    start: int
    groups: int
    size: int
    amount: int

    @property
    def length(self):
        return self.groups*self.amount


def _demands(t):
    """Return four ordered lists of vertical demands, with a bounded
    number of runs per list even when there are exponentially many bands.
    """
    a = t.board.a
    extra = max(0, -t.c)
    even = extra//2*a
    n = t.beta-max(t.c, 0)
    d = t.pairs
    # The only non-disjoint pairing uses lanes 0, 1 in front and 1, 2 last.
    overflow = max(0, d-even-n//2*t.rho)
    if overflow:
        if not (t.c < 0 and n % 2 == extra % 2 == 1 and overflow <= t.rho):
            raise ArithmeticError("invalid overlapping pair")
        front = d-overflow
    else:
        front = min(d, t.board.D) if t.m == 3 else d

    stages = [[], [], [], []]  # initial pairs, individual advances, returns, final pairs

    def add(tag, start, groups, size, value):
        if value < 0:
            raise ArithmeticError("negative demand")
        if value and groups:
            stages[tag].append(Run(start, groups, size, value))

    if overflow:
        add(0, 0, 1, 2, even+t.rho)
        add(0, 3, (n-3)//2, 2, t.rho)
        add(1, 1, 1, 1, a-overflow)
        add(1, 2, 1, 1, t.rho-overflow)
        add(3, 1, 1, 2, overflow)
    else:
        def pairs(start, count, amount, base):
            if not count or not amount:
                return
            ends = {0, count}
            for x in (front, d):
                l = (x-base)//amount
                for h in (l, l+1):
                    if 0 < h < count:
                        ends.add(h)
            ends = sorted(ends)
            for l, h in zip(ends, ends[1:]):
                x = base+l*amount
                first = max(0, min(amount, front-x))
                total = max(0, min(amount, d-x))
                i = start+2*l
                add(0, i, h-l, 2, first)
                add(1, i, 2*(h-l), 1, amount-total)
                add(3, i, h-l, 2, total-first)
        if n >= 2:
            pairs(0, 1, even+t.rho, 0)
            pairs(2, n//2-1, t.rho, even+t.rho)
        if n % 2:
            add(1, n-1, 1, 1, t.rho)
        # A spare whole lap may follow the other individual movements.
        add(1, n-1, 1, 1, (extra % 2)*a)
    add(2, n, t.beta-n, 1, t.y)
    if [sum(g.length for g in v) for v in stages] != [front, t.singles, t.returns, d-front]:
        raise ArithmeticError("wrong demand totals")
    return stages, front


def _program(t, front):
    """Each letter incurs one of four costs. Return short repeated words.
    Each element has the repeat count, leftmost moving row, group height
    and displacement magnitude for each letter, and the one-row drift.
    """
    D, j = t.board.D, t.j
    d = t.board.b//t.board.a
    r, m = t.pairs, t.m
    out = []

    def one(tag, row, size, width=D):
        if width:
            out.append((1, ((tag, row, size, width),), 0, 0))

    def cycle(rows, word, drift, origin):
        if rows < 0:
            raise ArithmeticError("negative number of cycles")
        if rows and word[0][-1]:
            out.append((rows, word, drift, origin))

    if m == 3:
        def down(n, w):
            cycle(n, ((1, d, d, w), (2, d-1, d+1, w)), -1, d-1)

        if t.c <= 0:
            if j != -1 or r != D:
                raise ArithmeticError("unexpected pair requirement")
            one(0, 0, 2*d+1, front)
            one(1, 2*d+1, d, front)
            one(1, 0, d, D-front)
            one(3, d, 2*d+1, D-front)
        elif r <= D:
            one(0, 0, 2*d+1, r)
            one(2, d, d+1, r)
            down(j, r)
            one(1, d-j, d, r)
            one(1, 2*d-j, d, r)
            one(1, 0, d, D-r)
            down(j, D-r)
            one(1, d-j, d, D-r)
            one(1, 2*d-j, d, D-r)
        else:
            last = r-D
            one(0, 0, 2*d+1)
            if j == -1:
                one(1, 2*d+1, d, D-last)
                one(2, d, d+1, last)
                one(3, d, 2*d+1, last)
            else:
                one(2, d, d+1)
                down(j, D)
                one(1, d-j, d, D-last)
                one(1, 2*d-j, d, D-last)
                one(1, d-j, d, last)
                one(2, d-j-1, d+1, last)
                one(3, d-j-1, 2*d+1, last)
    else:
        def raise_one(h, n, w):
            cycle(n, ((2, h-d, d, w), (1, h-d, d+1, w)), 1, h)

        def pair_swing(h, n, w):
            cycle(n, ((0, h, 2*d+1, w), (2, h+d+1, d, w),
                      (2, h+1, d, w)), 1, h)

        if r <= D:
            one(0, 0, 2*d+1, r)
            raise_one(2*d+1, j+1, r)
            one(1, 0, d+1, D-r)
            one(1, d+1, d+1, D-r)
            raise_one(2*d+2, j, D-r)
        else:
            v, x = divmod(r, D)
            h = v-1
            pair_swing(0, h, D)
            if x:
                pair_swing(h, 1, x)
                one(0, h+1, 2*d+1, x)
                one(0, h, 2*d+1, D-x)
                raise_one(h+2*d+1, 1, D-x)
                raise_one(h+2*d+2, j+1-v, D)
            else:
                one(0, h, 2*d+1)
                raise_one(h+2*d+1, j+2-v, D)
    return out


def _mode(tag):
    return -1 if tag == 2 else 1


def _segments(size, changes, focus, modulus):
    """Return the constant pieces of a sum of range additions."""
    points = {0, size, *focus}
    for i, j, _ in changes:
        points.update((i, j))
    points = sorted(points)
    if points[0] < 0 or points[-1] > size or focus[0] >= focus[1]:
        raise ArithmeticError("out-of-range movement")
    ret = []
    for i, j in zip(points, points[1:]):
        phase = sum(t for l, h, t in changes if l <= i < h) % modulus
        if ret and phase == ret[-1][1] and i not in focus:
            ret[-1] = (ret[-1][0]+j-i, phase)
        else:
            if i == focus[0]:
                idx = len(ret)
            ret.append((j-i, phase))
    if ret[idx][0] != focus[1]-focus[0]:
        raise ArithmeticError("the moving group is not in a common phase")
    return ret, idx


def _before(runs, used):
    """Complete demand intervals, including partial progress on the next."""
    done = 0
    changes = []
    for run in runs:
        n, w = divmod(min(used, run.length), run.amount)
        stop = run.start+run.size*n
        if n:
            changes.append((run.start, stop, run.amount))
        if w:
            changes.append((stop, stop+run.size, w))
        done += n
        used -= min(used, run.length)
    if used:
        raise ArithmeticError("movement exceeds its supply")
    return done, changes


def _demand(runs, value):
    """Packet in the specified cost unit and cost remaining on it."""
    for run in runs:
        if value < run.length:
            i, w = divmod(value, run.amount)
            p = run.start+i*run.size
            return (p, p+run.size), run.amount-w
        value -= run.length
    raise ArithmeticError("unassigned cost unit")


def _nth(runs, value):
    cursor = 0
    for run in runs:
        if value < run.groups:
            return cursor+value*run.amount
        value -= run.groups
        cursor += run.length
    if value:
        raise ArithmeticError("bad index")
    return cursor


class Pairs:
    """Four ordered streams of paired, single and reverse band movements."""
    replay = Exchange.replay

    def __init__(self, t):
        if t.kind() != 'pairs':
            raise ValueError("unavailable pair schedule")
        self.t, self.board, self.count = t, t.board, t.board.upper
        self.demands, front = _demands(t)
        self.program = _program(t, front)
        self.actions = sum(count*len(word) for count, word, _, _ in self.program)
        self.frames = self.actions + sum(r.groups for v in self.demands for r in v)
        self.width = 800*t.board.a*t.board.b
        self.required = self.frames*self.width
        self._check()

    def _check(self):
        expected = [sum(r.length for r in v) for v in self.demands]
        for count, word, _, _ in self.program:
            for tag, _, _, width in word:
                expected[tag] -= width*count
        if any(expected):
            raise ArithmeticError("cost disagreement")

    def _tell(self, act):
        s = self.board.sign
        amounts = [0]*4
        changes = []
        for count, word, drift, origin in self.program:
            rep = min(count, act//len(word))
            if drift and rep:
                end = origin+rep*drift
                lo = origin if drift > 0 else end+1
                changes.append((lo, lo+rep, word[0][3]))
                for tag, _, _, width in word:
                    amounts[tag] += rep*width
            elif rep:
                for tag, i, size, width in word:
                    amounts[tag] += width
                    changes.append((i, i+size, s*_mode(tag)*width))
            act -= rep*len(word)
            if rep == count:
                continue
            for tag, i, size, width in word[:act]:
                start = i+rep*drift
                changes.append((start, start+size, s*_mode(tag)*width))
                amounts[tag] += width
            tag, i, size, width = word[act]
            return amounts, changes, tag, i+rep*drift, size, width
        raise ArithmeticError("invalid action index")

    def _prefix(self, act):
        return act+sum(_before(runs, t)[0] for runs, t in zip(self.demands, self._tell(act)[0]))

    def state(self, i):
        if type(i) is not int or not 0 <= i < self.frames:
            raise IndexError(i)
        s = self.board.sign
        # An action gets one frame plus one per demand endpoint it crosses.
        act = _last(self.actions, i, self._prefix)
        amounts, changes, tag, at, size, width = self._tell(act)
        demand = self.demands[tag]
        k = _before(demand, amounts[tag])[0]+i-self._prefix(act)
        part = min(width, max(0, _nth(demand, k)-amounts[tag]))
        amounts[tag] += part
        sign = s*_mode(tag)
        if part:
            changes.append((at, at+size, sign*part))
        phases = []
        for j, runs in enumerate(self.demands):
            phases.extend((x, y, -s*_mode(j)*h)
                          for x, y, h in _before(runs, amounts[j])[1])
        if part < width:
            focus, remaining = _demand(demand, amounts[tag])
            delta = min(width-part, remaining)*sign
        else:
            focus, delta = (0, 1), 0
        rows, ix = _segments(self.t.alpha, changes, (at, at+size), self.board.b)
        bands, iy = _segments(self.t.beta, phases, focus, self.board.a)
        return rows, bands, (ix, iy, delta) if delta else None

    def frame(self, i):
        if self.board.W < self.required:
            raise ValueError("insufficient width")
        a, b = self.board.a, self.board.b
        last = i+1 == self.frames
        right = self.board.W if last else (i+1)*self.width
        return tuple(_swap_frame(a, b, i*self.width, right, last, *self.state(i)))


def equality(t):
    kind = t.kind()
    if kind == 'pairs':
        return Pairs(t)
    if kind == 'whole':
        return Exchange(t.board, t.beta, t.m, t.m, (Batch(t.alpha, 1, t.board.sign*t.board.D),))
    if kind == 'ordinary':
        r = 2 if t.m == 2 and 2*t.ell < t.board.a else 1
        return schedule(t.board, Passes(t.beta, t.m, t.ell, t.j, t.rho, t.c, r))
    return None
