"""Bounds and indexed packings for W = (a+s)b, H = tb + aR.

The public bounds and verify functions accept the original positive integers.
Coordinates are in gcd-reduced units, in the original order of the walls.
A passing path_test is only a necessary condition for attaining the area
count. It checks the supplied wall order. The upper bound tries both
orders independently of the lower plan's transpose flag. See
displacement.tex and mixed-vacancies.tex.

The optional fixed upper bound uses the entire proof for 899 by 1479,
including the marker calculation and the geometric order arguments.
The classifier never enumerates marker histories or transfer states.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, bar_bound, normalized
from inverse_stacks import bounds as inverse_bounds
from lattice_strip import feasible
from multiples import bounds as multiple_bounds
from reverse_steps import find as backward
from thin import floor_sum
from triangle import columns


def _ceil(p, q):
    return -(-p // q)


@dataclass(frozen=True)
class _Board:
    W: int
    H: int
    a: int
    b: int
    h: int
    s: int
    t: int
    R: int
    transpose: bool

    @property
    def e(self):
        return self.s * self.H % self.a

    @property
    def area(self):
        return (self.a + self.s) * self.H // self.a

    @property
    def displacement(self):
        return self.t > 0 and 0 < self.h*self.e < self.a - self.s


def _boards(W, H, u, v):
    W, H, a, b, _ = normalized(W, H, u, v, 1)
    a, b = sorted((a, b))
    if a == 1:
        return
    h = pow(b, -1, a)
    for X, Y, flip in ((W, H, False), (H, W, True)):
        s = X // b - a
        t = h * Y % a
        if X % b == 0 and 0 < s < a and Y >= t * b:
            yield _Board(X, Y, a, b, h, s, t, (Y - t*b)//a, flip)


def _section(a, h, d, B, F, e, c, lo, hi, left, right, demand):
    """Check one interval of deficits and one value of c.

    L is in [lo,hi] and obeys the thread inequalities. An optional path
    budget requires L + c*delta >= demand. At a fixed delta, two Euclidean
    floor sums count the solutions over all R0. The remaining interior is
    one bounded three-dimensional integer feasibility problem.
    """
    right = min(right, e - lo)
    if h > 1:
        right = min(right, h*(hi+e)//(h-1))
    if demand is not None:
        if c == 0:
            lo = max(lo, demand)
            right = min(right, e - demand)
        else:
            left = max(left, _ceil(demand - hi, c))
            if c > 1:
                left = max(left, _ceil(demand - e, c-1))
            elif demand > e:
                return False
    if lo > hi or left > right:
        return False

    # R0 may be reduced modulo a. The quotient in the congruence is free.
    F = min(F, a-1)
    d %= a
    for delta in (left, right):
        low = max(lo, -e + delta - delta//h)
        if demand is not None:
            low = max(low, demand - c*delta)
        high = min(hi, e - delta)
        if low <= high:
            offset = B - d*delta
            if (floor_sum(F+1, a, h, offset-low)
                    > floor_sum(F+1, a, h, offset-high-1)):
                return True
    if right - left < 2:
        return False

    # Variables (delta, R0, z). Substitute L = B - d*delta + h*R0 + a*z.
    def row(p, q, r):
        # p*L + q*delta + r >= 0
        return q - p*d, p*h, p*a, r + p*B

    planes = [
        (1, 0, 0, -left-1), (-1, 0, 0, right-1),
        (0, 1, 0, 0), (0, -1, 0, F),
        row(1, 0, -lo), row(-1, 0, hi),
        row(-1, -1, e), row(h, 1-h, h*e),
    ]
    if demand is not None:
        planes.append(row(1, c, -demand))
    return feasible([(r,) for r in planes]) is not None


def _deficits(p, visits):
    """Intervals for delta, each with its extra lower bound on L+c*delta."""
    if not visits:
        yield 0, p.e, None
        return
    a, h, e = p.a, p.h, p.e
    if 2*h*e >= a:
        yield 0, e-1, None
        return
    # The end estimate for f distinct joins is fa+t-2h*mu <= H/b.
    # Its integer upper bound on f changes at most
    # once as delta varies, because 2h*e < a. With f <= K, the repeated
    # visits argument permits a negative endpoint only if
    # a-t <= K*h*(e-delta)+delta. If K=0 even a first visit is impossible.
    k, r = divmod(p.R, p.b)
    split = e - _ceil(a*(p.b-r), 2*h*p.b)
    u, m = a - p.t, p.s*p.t//a
    for left, right, K in ((0, split, k+1), (max(0, split+1), e-1, k)):
        if left > right:
            continue
        rate = K*h
        if rate <= 1:
            last = right if rate and u <= e else left-1
        else:
            last = (rate*e - u)//(rate-1)
        if left <= last:
            yield left, min(right, last), None
        if right > last:
            yield max(left, last+1), right, _ceil(m, h)


def _passes(p, visits):
    a, b, h, e = p.a, p.b, p.h, p.e
    d, m = h*b//a, p.s*p.t//a
    xi, phi = p.W % a, p.H % a
    k = p.R // b
    for U, V in ((xi, phi), (xi-a, phi-a)):
        F = (e*b - U*V)//a
        if F < 0:
            continue
        B = (p.s*V - e)//a
        # With mu=0 every group has a single height. L=0, there are no
        # jumps, and the path sum requires m <= h*e*c even if 2*h*e >= a.
        if visits and m <= h*e*k and ((d*e-B)*b) % a <= F:
            return True

        # Increase c to floor((R-dL)/b). The lower bounds improve. The
        # upper bound hL+ac <= ceil(aR/b) holds since hL+ac <= (aR+L)/b
        # and L < b. Since |dL| < b this leaves only three possible c.
        for c in (k, k+1, k-1):
            if c < 0:
                continue
            lo = max(-e, _ceil(m-a*c, h))
            hi = min(e, (p.R-b*c)//d, (_ceil(a*p.R, b)-a*c)//h)
            if lo > hi:
                continue
            for left, right, demand in _deficits(p, visits):
                if visits and left == 0 and 2*h*e < a:
                    # With delta=0 the same end bound applies to the number
                    # D of groups, separately in each of the h*e vacancy
                    # classes. Descent requires D >= a*ceil((a-t)/(h*e))
                    # + t - 2*h*e. Otherwise the path sum gives h*L >= m.
                    need = a*_ceil(a-p.t, h*e) - a*c - 2*h*e
                    low = max(lo, _ceil(min(m, need), h))
                    if _section(a, h, d, B, F, e, c, low, hi, 0, 0, demand):
                        return True
                    left = 1
                if left <= right and _section(a, h, d, B, F, e, c, lo, hi,
                                              left, right, demand):
                    return True
    return False


def path_test(W, H, a, b, *, visits=True):
    """Test the supplied axis order after gcd reduction. None means off domain.

    False excludes the area count. True leaves it possible. Set visits=False
    for precisely the displayed displacement test, without the extra path
    inequalities or the single-height observation at zero row deficit.
    The strengthened version keeps the actual height in the end estimate
    and also counts by group number when the column deficit vanishes.
    """
    if type(visits) is not bool:
        raise ValueError("visits must be boolean")
    for p in _boards(W, H, a, b):
        if not p.transpose and p.displacement:
            return _passes(p, visits)
    return None


def _tight(p):
    """Return (C0, necessary row threshold) on the tight complementary domain."""
    if not p.displacement:
        return None
    a, b, h, e = p.a, p.b, p.h, p.e
    xi, eta = p.W % a, a - p.H % a
    if xi > eta and e*b == (a-xi)*eta and h*eta < a:
        return (p.s*eta+e)//a, b*_ceil(eta, e) - (h*b//a)*e
    return None


def _cell(x, y, w, h, columns, index):
    row, col = divmod(index, columns)
    return Grid(x + col*w, y + row*h, w, h, 1, 1)


def _pair(W, H, a, b):
    """Best pair of parallel grids in either orientation, by floor sums."""
    x, y = columns(H, a, b, W//b, W//a)
    rows = x*(W//b) + y*(W//a)
    if rows < W*H//(a*b):
        i, j = columns(W, a, b, H//b, H//a)
        cols = i*(H//b) + j*(H//a)
        if cols > rows:
            return "columns", i*a, cols
    return "rows", x*a, rows


def _pair_tile(W, H, a, b, cut, method, i, x=0):
    if method == "columns":
        first = (cut//a)*(H//b)
        if i < first:
            return _cell(x, 0, a, b, cut//a, i)
        return _cell(x+cut, 0, b, a, (W-cut)//b, i-first)
    first = (cut//a)*(W//b)
    if i < first:
        return _cell(x, 0, b, a, W//b, i)
    return _cell(x, cut, a, b, W//a, i-first)


def _step_tile(plan, i):
    """The three grids per backward step and the right-hand finishing grid."""
    a, b, s = plan.a, plan.b, plan.W//plan.b - plan.a
    h, e = pow(b, -1, a), s*plan.H % a
    K = (a - plan.H % a)//e
    n = b//K
    Z = (a-h*e)*b
    vertical = n*(K+1)*(a-h*e)
    horizontal = s*((Z+e)//a)
    j, z = divmod(i, vertical + horizontal)
    if j == K:
        return _cell(a*b, K*Z, b, a, s, z)
    x = j*a*n
    bottom = n*(j+1)*(a-h*e)
    if z < bottom:
        return _cell(x + s*b, 0, a, b, n, z)
    if z < vertical:
        return _cell(x, (j+1)*Z + e, a, b, n, z-bottom)
    return _cell(x, j*Z, b, a, s, z-vertical)


def _period(W, H, a, b):
    return (multiple_bounds if b % a == 1 else inverse_bounds)(W, H, a, b)


@dataclass(frozen=True)
class Plan:
    """One base packing plus whole rows, or a pair of ordinary grids.

    For a pair of grids, cut is their dividing coordinate relative to the
    packed region, which may be the residual corner. For a period or a
    backward construction it is the height of the base.
    """
    W: int
    H: int
    a: int
    b: int
    transpose: bool
    method: str
    cut: int
    count: int

    def _read(self, i):
        W, H, a, b, cut = self.W, self.H, self.a, self.b, self.cut
        if self.method in ("rows", "columns"):
            return _pair_tile(W, H, a, b, cut, self.method, i)
        if self.method in ("corner rows", "corner columns"):
            t = H*pow(b, -1, a) % a
            height = t*b
            if i < t*b:
                return _cell(0, 0, a, b, b, i)
            base = self.count - (W//b)*((H-height)//a)
            if i >= base:
                return _cell(0, height, b, a, W//b, i-base)
            return _pair_tile(W-a*b, height, a, b, cut,
                              self.method.removeprefix("corner "), i-t*b, a*b)
        base = self.count - (W//b)*((H-cut)//a)
        if i >= base:
            return _cell(0, cut, b, a, W//b, i-base)
        if self.method == "complementary steps":
            return _step_tile(self, i)
        if self.method == "backward steps and rows":
            # The retained tiles form a prefix of the full-period reader.
            top = cut + a*((-cut*pow(a, -1, b)) % b)
            return backward(W, top, a, b).tile_at(i)
        if self.method == "period and rows":
            return _period(W, cut, a, b)[1].tile_at(i)
        raise ValueError("unknown packing method")

    def tile_at(self, index):
        """Read a singleton Grid at a zero-based index, without expanding the plan."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        g = self._read(index)
        return Grid(g.y, g.x, g.h, g.w, 1, 1) if self.transpose else g


def _lower(p):
    W, H, a, b, N = p.W, p.H, p.a, p.b, p.area

    def record(method, cut, count):
        return Plan(W, H, a, b, p.transpose, method, cut, count)

    if p.t == 0:
        return record("rows", H, N)
    tight = _tight(p)
    if (tight and tight[0] == p.e and (a - H%a) % p.e == 0
            and p.R >= tight[1]):
        return record("complementary steps", p.t*b + a*tight[1], N)

    # The last two horizontal grids of Mixed, Section 10, can be
    # shortened together. The first axis has one period, so r=1 and
    # the unused height covers the whole width. The prefix through all
    # triples and the first s*(U+w)/a tiles of the right-hand grid ends
    # at cut=(l+1)*U+w. The discarded strip has height ab-(U+w), a
    # multiple of a strictly between 0 and ab, so the reader at the next
    # period recovers exactly that prefix. Fill any extra height by rows.
    if p.R % b:
        top = H + (-p.R % b)*a
        steps = backward(W, top, a, b)
        if steps is not None and not steps.transpose:
            r, length, w, q = steps.parameters()
            cut = (length+1)*(a-q)*b + w
            if r == 1 and cut <= H:
                return record("backward steps and rows", cut, N)
    if p.R >= b:
        extra = p.R % b
        base = H - extra*a
        _, core = _period(W, base, a, b)
        if core is None or core.count + extra*(W//b) < N:
            if backward(W, base, a, b) is not None:
                return record("backward steps and rows", base, N)
        if core is not None:
            return record("period and rows", base, core.count + extra*(W//b))

    # Compare a direct pair of grids with the same optimization only on
    # the sb by tb corner. The adjacent ab by tb rectangle contains b*t
    # vertical tiles. Above both rectangles R rows fill the width exactly.
    direct = record(*_pair(W, H, a, b))
    if direct.count == N:
        return direct
    method, cut, n = _pair(p.s*b, p.t*b, a, b)
    count = p.t*b + p.R*(W//b) + n
    if count > direct.count:
        return record("corner " + method, cut, count)
    return direct


_FIXED = "899 by 1479 order proof"


def _exclude(p):
    """Name a general obstruction to the area count, if one applies."""
    a, b, h, s, t, e = p.a, p.b, p.h, p.s, p.t, p.e
    if not t:
        return None
    if e*b < bar_bound(p.W, p.H, a):
        return "short-side bar product"
    tight = _tight(p)
    if tight:
        C, threshold = tight
        if C > e or (C == e and p.R < threshold):
            return "tight complementary product"
    if s % h == 0 and s+t <= a and e:
        M = (s//h)*t//a
        K = max(1, _ceil(M, e))
        if K >= 2 and p.R < K*b and a-t > K*h*e and M >= K*(e-1):
            return "between successive periods"
    if p.displacement and not _passes(p, True):
        return "displacement and path bounds"

    # Any earlier success would extend by horizontal rows to the next
    # multiple-period board. Each row raises the area count by exactly Q.
    K = max(1, _ceil(p.R, b))
    height = (K*a+t)*b
    upper, _ = _period(p.W, height, a, b)
    if upper is not None and upper < (a+s)*height//a:
        return "extension to a full period"
    return None


@dataclass(frozen=True)
class Bounds:
    """A constructive lower bound and an upper bound, with their justifications."""
    upper: int
    plan: Plan
    proof: str

    @property
    def lower(self):
        return self.plan.count

    @property
    def exact(self):
        return self.lower == self.upper

    @property
    def fixed(self):
        """Whether the upper bound relies on the separate fixed-instance proof."""
        return self.proof == _FIXED


def bounds(W, H, a, b, *, use_fixed=True):
    """Try both wall orders. Return Bounds, or None outside the width promise.

    The promise after gcd reduction is W=(a+s)b with 0<s<a and H=tb+aR,
    0<=t<a, R>=0 in some order. The t=0 case is a complete grid.
    The record's lower and upper can differ. Only counts up to lower are
    certified by plan. Only counts above upper are ruled out.
    """
    if type(use_fixed) is not bool:
        raise ValueError("use_fixed must be boolean")
    boards = tuple(_boards(W, H, a, b))
    if not boards:
        return None
    plan = max(map(_lower, boards), key=lambda z: z.count)
    N = boards[0].area
    proof = next((reason for p in boards if (reason := _exclude(p))), None)
    if use_fixed and not proof:
        # Appending rows also transfers this exclusion to smaller heights
        # of the same residue. Its lower packing is entirely independent.
        if any((p.W, p.a, p.b, p.t) == (899, 19, 29, 13) and p.H <= 1479
               for p in boards):
            proof = _FIXED
    upper = N - int(proof is not None)
    if plan.count > upper:
        raise ArithmeticError("displacement bounds disagree")
    return Bounds(upper, plan, proof or "area")


def verify(W, H, a, b, n, plan):
    """Rebuild the canonical lower packing. No path test or tile read is needed."""
    normalized(W, H, a, b, n)
    if type(plan) is not Plan:
        return False
    fields = vars(plan)
    if fields.keys() != Plan.__annotations__.keys():
        return False
    if any(type(fields[k]) is not t for k, t in Plan.__annotations__.items()):
        return False
    expected = max(map(_lower, _boards(W, H, a, b)),
                   key=lambda z: z.count, default=None)
    return plan == expected and n <= plan.count


@dataclass(frozen=True)
class Transfer:
    """The last exceptional length and the exact tail in normalized units.

    State counts apply to transfers taking one edge per unit of length.
    They say nothing about the cost of obtaining the early terminal weights.
    """
    a: int
    Q: int
    T: int
    start: int
    states: int | None

    @property
    def last_failure(self):
        """Last X for which the gain from X to X+a is not Q."""
        return self.T - self.a

    @property
    def deterministic_states(self):
        return self.T + 1 if self.states is not None else None

    def tail_count(self, X):
        """Exact optimum for X >= start. The formula omits earlier lengths."""
        if type(X) is not int or X < 0:
            raise ValueError("expected a nonnegative integer length")
        if X < self.start:
            return None
        return self.Q*X//self.a - int(X < self.T and (self.T-X) % self.a == 0)


def transfer(W, a, b):
    """Recognize the proved families, with a coprime pair of tile lengths.

    Unit edges depend on the scale. No state counts are inferred for an
    unreduced tile pair or for the inverse family outside the tail hypothesis.
    """
    if any(type(v) is not int or v <= 0 for v in (W, a, b)):
        raise ValueError("expected positive integer lengths")
    a, b = sorted((a, b))
    Q, residue = divmod(W, b)
    s = Q - a
    if a <= 2 or gcd(a, b) != 1 or residue:
        return None
    m = a//4 - 1
    if a == 3 and Q == 2 and b >= 8 and b % 3 == 2:
        # Before b only horizontal rows fit. They attain area except in
        # residue 2, where a vertical band at X=b recovers the missing tile.
        T, start, sharp = b, 0, True
    elif not 0 < s < a:
        return None
    elif not a % 4 and m >= 4 and s == 2*m+1 and b % a == 1 and b//a >= m:
        T = (m*a+s)*b
        J = _ceil(m-1, 3)
        start = max(2*a-1, J*a+s-1)*b
        sharp = True
    else:
        h = pow(b, -1, a)
        if s % h or gcd(s, a) != 1:
            return None
        x = s//h
        t = pow(x, -1, a)
        M = x*t//a
        if M < 2 or s+t > a or 2*t <= a or x*(t*b % a) > b:
            return None
        T = (M*a+t)*b
        J = max(1, M - x//3)
        start = (J*a + a-1)*b
        sharp = 2*(x//3) >= M+2
    tau, r = divmod(T, a)
    states = tau//2*a + (a if tau % 2 else r)
    return Transfer(a, Q, T, start, states if sharp else None)
