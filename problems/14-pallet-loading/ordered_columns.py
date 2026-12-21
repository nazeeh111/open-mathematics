"""A phase-order test for a single special sample and three levels.

The arithmetic decision and schedule construction never iterate over
the residues. The optional replay checks small instances by expansion.
"""
from dataclasses import dataclass

from band_geometry import Exchange, _swap_frame
from cyclic import Grid, verify_grids
from distant import _compact
from paired_pass import _segments
from signed_bands import Strip


@dataclass(frozen=True)
class Threshold:
    board: Strip
    alpha: int
    beta: int
    rho: int
    ell: int
    sign: int
    h: int

    @property
    def m(self):
        """Number of bands receiving positive letters in the transformed walk."""
        c = (self.beta*self.rho-3)//self.board.a
        return self.beta-c if self.sign > 0 else c

    @property
    def n(self):
        return self.beta-self.m

    @property
    def X(self):
        return self.rho if self.sign > 0 else self.board.a-self.rho

    @property
    def t(self):
        return self.board.a-self.X

    @property
    def P(self):
        return self.m*self.X

    @property
    def R(self):
        return self.n*self.t

    @property
    def u(self):
        return self.m//2*self.X

    @property
    def v(self):
        return self.n//3*self.t

    @property
    def extreme(self):
        return 3*min(self.ell, self.board.a-self.ell) < self.board.a

    @property
    def minimum(self):
        if self.extreme:
            return (self.n+2)//3*self.t
        return max((self.P-self.u+1)//2, self.P-self.sign-self.u-self.v,
                   self.t+self.sign if self.n == 3 else 0)


def threshold(W, H, a, b):
    """Take a coprime compacted board. Require the unrounded endpoint."""
    if not (4 <= a < b <= min(W, H)):
        return None
    t = Strip(W, H, a, b, 1)
    if not t.F or t.D != 1 or t.F+1 >= b or t.error:
        return None
    alpha = H*pow(a, -1, b) % b
    beta = (H-alpha*a)//b
    if not (1 <= beta < a and t.S-beta == 3):
        return None
    ell, rho = -b % a, -W % a
    c, r = divmod(beta*rho-3, a)
    if r or not 0 <= c < beta:
        raise ArithmeticError("inconsistent phase total")
    if 3*ell < a:
        sign, h = 1, t.F//a
    elif 3*ell > 2*a:
        sign, h = -1, t.F//a+1
    else:
        sign = 1 if 2*ell > a else -1
        h = t.F//a+int(sign == 1)
    return Threshold(t, alpha, beta, rho, ell, sign, h)


def _middle(p):
    """Runs of signed letters, with no numerical-length loops."""
    h, s = p.minimum, p.sign
    r = min(p.v, h-s)
    d = p.P-s-h-r
    if not (0 <= d <= p.u and 0 <= r <= p.v):
        raise ArithmeticError("inconsistent packet counts")
    runs = []

    def put(count, word):
        if count > 0 and word:
            runs.append((count, word))

    if s < 0 and not r:
        put(d, (-1, -1, 2))
        put(p.P-2*d, (-1, 1))
        put(1, (-1, -1, -1))
        return runs, d, r
    if s < 0:
        put(1, (-3,))
    if r == h-s:
        x = p.P-3*h
        put(x, (2, -1, 2, -3))
        put((h-x)//2, (2, 1, -3, 1, 2, -3))
        put((h-x) % 2, (2, 1, -3))
    else:
        # Keep only the first d pairs of a maximally paired word.
        remaining = d

        def split(count, word):
            nonlocal remaining
            width = word.count(2)
            full = min(count, remaining//width)
            put(full, word)
            remaining -= full*width
            count -= full

            def expand(k):
                out = []
                for f in word:
                    if f == 2 and not k:
                        out.extend((1, 1))
                    else:
                        out.append(f)
                        k -= int(f == 2)
                return tuple(out)

            if count and remaining:
                put(1, expand(remaining))
                count -= 1
                remaining = 0
            put(count, expand(0))

        blocks = r+s
        singles = p.R-3*r
        first = min(blocks-1, singles)
        split(first, (2, -1, 2, -3))
        split(blocks-first-1, (2, 1, -3))
        cycles, last = divmod(singles-first, 2)
        split(cycles, (2, -1, -1))
        split(1, (2, -1, 2, -3) if last else (2, 1, -3))
        if remaining:
            raise ArithmeticError("not enough pairs")

    if s > 0:
        # No triple follows the last block.
        count, word = runs.pop()
        put(count-1, word)
        put(1, word[:-1])
    return runs, d, r


def _extreme(p):
    """The larger packets all have negative sign. Refill up to level three."""
    out = []
    left = p.P
    if p.sign > 0:
        out.append((1, (1, 1, 1)))
        left -= 3
    for size, count in ((3, p.v), (p.n % 3, p.t)):
        if not size or not count:
            continue
        n = min(left//size, count)
        if n:
            out.append((n, (-size,)+(1,)*size))
            count -= n
            left -= n*size
        if count and left:
            out.append((1, (-size,)+(1,)*left))
            left = 0
            count -= 1
        if count:
            out.append((count, (-size,)))
    if left:
        raise ArithmeticError("incomplete refill")
    return out, 0, p.v

def _locate(p, runs, index):
    """Index by action. Return current letter, horizontal prefix and
    completed counts of +1, +2, -1, -2, -3 in the transformed walk.
    """
    shifts = [0]*6
    pos = 0
    for count, word in runs:
        rep, rem = divmod(index, len(word))
        for j, f in enumerate(word):
            num = min(count, rep)+int(rep < count and j < rem)
            shifts[f] += num
            k = f*p.sign
            pos += num*((k*p.board.b+(k*p.ell)%p.board.a)//p.board.a)
        if rep < count:
            return word[rem], pos, shifts
        index -= count*len(word)
    raise IndexError(index)


def _bands(p, d, r, shifts, letter):
    """Cutoffs in the two lists of bands, with one possible partial triple."""
    changes = []
    focus = None
    s, m, n = p.sign, p.m, p.n

    def add(i, j, value):
        if i < j and value:
            changes.append((i, j, value))

    def stream(start, size, used, length, sign, active):
        nonlocal focus
        k, step = divmod(used, length)
        stop = start+k*size
        add(start, stop, sign*length)
        add(stop, stop+size, sign*step)
        if active:
            focus = stop, stop+size

    if p.extreme:
        stream(0, 1, shifts[1], p.X, -s, letter > 0)
        stream(m, 3, shifts[-3], p.t, s, letter == -3)
        k = n % 3
        if k:
            add(m+n-k, m+n, s*shifts[-k])
            if letter == -k:
                focus = m+n-k, m+n
        return changes, focus

    # Consecutive singleton steps on a pair count as one pair motion.
    single = shifts[1]
    paired = 2*(p.u-d)
    done, odd = divmod(min(single, paired), 2)
    packets = shifts[2]+done
    stream(0, 2, packets, p.X, -s, letter == 2)
    j = 2*(packets//p.X)
    add(j, j+odd, -s)
    add(m-1, m, -s*max(0, single-paired))
    if letter == 1:
        i = j+odd if single < paired else m-1
        focus = i, i+1

    # Divide the negative bands into one possible split triple, whole
    # triples and single bands. A split triple receives three single
    # letters per split advance. Two intervening triple slots are blocked.
    split = (p.v-r) % p.t
    small, large = shifts[-1], shifts[-3]

    def partial(num):
        x = min(3*split, max(0, num-int(s < 0)))
        l, h = divmod(x, 3)
        blocked = 2*l+min(h, 2)
        return min(p.t-split, num-blocked) if split else 0

    used = partial(large)
    turn = letter == -3 and partial(large+1) != used
    if split:
        z, w = divmod(min(small, 3*split), 3)
        add(m, m+3, s*(used+z))
        add(m, m+w, s)
        if turn:
            focus = m, m+3
        elif letter == -1 and small < 3*split:
            focus = m+w, m+w+1
    stream(m+3*int(bool(split)), 3, large-used, p.t, s,
           letter == -3 and not turn)
    start = m+3*((r+p.t-1)//p.t)
    stream(start, 1, max(0, small-3*split), p.t, s, letter == -1 and small >= 3*split)
    return changes, focus


class Ordered:
    replay = Exchange.replay

    def __init__(self, p):
        if p.h < p.minimum:
            raise ValueError("the order bound fails")
        self.p, self.board, self.count = p, p.board, p.board.upper
        self.runs, self.d, self.r = _extreme(p) if p.extreme else _middle(p)
        self.frames = sum(q*len(w) for q, w in self.runs)
        self.width = 320*p.board.a*p.board.b
        self.required = self.frames*self.width
        self._check()

    def _check(self):
        p = self.p
        a = p.board.a
        pos = neg = cost = 0
        for count, word in self.runs:
            for f in word:
                pos += max(0, f)*count
                neg += max(0, -f)*count
                cost += count*(p.sign*f*p.ell % a)
        if (pos != p.P or neg != p.R or
                cost+(p.h-p.minimum)*a != p.board.F):
            raise ArithmeticError("inconsistent letter totals")

    def state(self, i):
        if type(i) is not int or not 0 <= i < self.frames:
            raise IndexError(i)
        p = self.p
        a, b = self.board.a, self.board.b
        f, h, shifts = _locate(p, self.runs, i)
        changes, focus = _bands(p, self.d, self.r, shifts, f)
        k = p.sign*f
        end = h+(k*b+(k*p.ell)%a)//a
        if i+1 == self.frames:
            end += p.h-p.minimum
            if end != p.alpha:
                raise ArithmeticError("incomplete advance")
        rows, r = _segments(p.alpha, [(0, h, 1)], (min(h, end), max(h, end)), b)
        bands, c = _segments(p.beta, changes, focus, a)
        if bands[c][0] != abs(k):
            raise ArithmeticError("incorrect moving group")
        return rows, bands, (r, c, 1 if k > 0 else -1)

    def frame(self, i):
        if self.board.W < self.required:
            raise ValueError("insufficient width")
        last = i+1 == self.frames
        end = self.board.W if last else (i+1)*self.width
        return tuple(_swap_frame(self.board.a, self.board.b, i*self.width,
                                 end, last, *self.state(i)))


def six_grids(A, B, u, v):
    W, H, a, b, flip = _compact(A, B, u, v)
    if not (a == 9 and b >= 31 and b % 9 == 4):
        return None
    if W == 8*b+24:
        W, H, flip = H, W, not flip
    j, r = divmod(W-5*b-1, 9*b)
    if H != 8*b+24 or j < 0 or r:
        return None
    d = b//9
    boxes = [Grid(0, 0, b, 9, 3, 8*d+4),
             Grid(3*b, 0, b, 9, 2, 3*d+2),
             Grid(3*b, 9*(3*d+2), 9, b, 2*d+1, 5),
             Grid(0, 8*b+6, b, 9, 5, 2)]
    if j:
        boxes.extend((Grid(5*b+1, 0, b, 9, 9*j, 3*d+4),
                      Grid(5*b+1, 9*(3*d+4), 9, b, b*j, 5)))
    if flip:
        boxes = [Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in boxes]
    count = 40*d+31+j*H
    if (not verify_grids(A, B, u, v, count, boxes) or
            sum(g.columns*g.rows for g in boxes) != count or
            W*H-9*b*count != 24+9*b):
        raise ArithmeticError("six-grid certificate failed")
    return tuple(boxes)
