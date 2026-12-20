"""Gap constructions and interval bounds in a negative-sign height class.

All public functions take original dimensions. A plan is a proof by
arithmetic at its lower count. Its upper count may require a search.
"""
from dataclasses import dataclass, fields

from cyclic import normalized, verify_grids, Grid
from distant import _compact
from mixed_strip import Budget, find, restore, scan, SearchLimit, _short_c
from grid_kernel import best_k
from period import reduce_width
from wall_words import _limit
from signed_bands import Strip
from turns import _cover, _min_residue, _Way


@dataclass(frozen=True)
class Steps:
    k: int
    L: int
    z: int
    tau: int
    q: int
    c: int
    layers: int

    @property
    def height(self):
        return self.layers*self.z

    @property
    def cost(self):
        return self.layers*self.tau

    @property
    def copies(self):
        return self.layers*self.c

    @property
    def r(self):
        return self.z-self.c*self.k

    @property
    def mixed(self):
        return self.cost+self.copies*self.L

    @property
    def shared(self):
        return min(self.copies, self.q)

    @property
    def selection_limit(self):
        d = 2*self.layers-1
        return self.cost + min(self.L+self.tau, ((self.c+d-1)//d)*self.L)

    def cutoff(self, t):
        x, y = _cover(t.D, t.b, t.a)
        cutoff = min((x+y)*self.cost, self.selection_limit)
        if self.layers == 1:
            n, h = divmod(self.c, self.q)
            cutoff = max(cutoff, (n+1)*self.tau+min(h*self.L, self.tau))
        return cutoff


@dataclass(frozen=True)
class GapPlan:
    board: Strip
    alpha: int
    beta: int
    steps: Steps
    move: _Way
    error: int
    lower: int
    upper: int

    @property
    def correction(self):
        return self.error+(self.upper-self.lower)*self.board.a-self.move.cost


def _data(W, H, a, b):
    if not 4 <= a < b <= min(W, H):
        return None
    t = Strip(W, H, a, b, -1)
    if not (t.D and t.F and t.D+t.F <= b):
        return None
    alpha = H*pow(a, -1, b) % b
    beta = (H-alpha*a)//b
    m = t.S-beta
    if not 1 <= beta < m <= a:
        return None
    L, k = _min_residue(b, 0, a, 1, beta)
    tau, z = _min_residue(-b, 0, a, 1, m-1)
    if z <= beta or z*L+k*tau != a:
        return None
    q, rem = divmod(m*tau+z*t.F, a)
    h, rem2 = divmod(m*L-k*t.F, a)
    if rem or rem2 or min(q, h) <= 0:
        return None
    c = (z-beta+k-1)//k
    return t, alpha, beta, Steps(k, L, z, tau, q, c, h)


def _choices(t, s):
    D, a, b = t.D, t.a, t.b
    ways = [_Way(D, "extra"), _Way(b-D-t.F, "opposite"),
            _Way(s.mixed, "mixed")]
    val, w = min(_min_residue(j*b, -j*D, a, 1, a, s.cost) for j in (-1, 1))
    ways.append(_Way(val, "single", w))
    x, y = sorted(_cover(D, b, a), reverse=True)
    if y and x+y <= a:
        cost = (x+y)*s.cost+y*(s.copies-s.shared)*s.L
        ways.append(_Way(cost, "pair", x, y))
    return ways


def _shifts(t, s, w):
    """Horizontal displacement on each leading set of vertical bands."""
    if w.kind == "single":
        return ((s.k, -s.q*t.D),)
    if w.kind == "mixed":
        return (s.k, -(s.q+s.copies)*t.D), (s.r, s.layers*(t.b-t.D))
    if w.kind == "pair":
        x = (t.D-w.index*t.b) % t.a
        y = (t.D-w.copies*t.b) % t.a
        return (s.k, -s.copies*x-s.shared*y-(s.q-s.shared)*t.D), (s.r, s.layers*(t.D-x-y))
    raise ValueError("move uses a separate walk")


def _finish(t, beta, s, w):
    if w.direct(t):
        return True
    if w.kind == "single":
        return _single_finish(t, beta, s)
    group = _shifts(t, s, w)
    return all((t.W+sum(d for k, d in group if i < k)) % t.a == 0
               for i in (0, *(k for k, d in group)) if i < beta)


def _winner(t, beta, s):
    # A smaller tied single weight retains a nonzero correction if possible.
    return min(_choices(t, s), key=lambda w:
               (w.cost, not w.direct(t), not _finish(t, beta, s, w), w.index))


def _single_finish(t, beta, s):
    """Settle q identical displacements shared over stacks of k bands."""
    rho = t.W % t.a
    total = s.q*t.D
    if not rho:
        return total % t.a == 0
    cost = beta//s.k*rho
    return beta % s.k == 0 and total >= cost and (total-cost) % t.a == 0


def _rigid(t, beta, s, e):
    """Test whether the exact sample profile forces the band allocation."""
    if not 0 < e < min(t.D, t.b-t.D-t.F, t.a):
        return False
    w = (t.D*pow(t.b, -1, t.a)-1) % t.a+1
    if e != w*s.cost:
        return False
    # A cheaper or tied corrected shift makes this test inapplicable.
    best = min(_min_residue(j*t.b, -j*t.D, t.a, 1, t.a, s.cost)
               for j in (-1, 1))
    if best != (e, w):
        return False
    if s.layers == 1:
        n, r = divmod(s.c, s.q)
        if e < (n+1)*s.tau+min(r*s.L, s.tau):
            return True
    return (e < s.selection_limit and sum(_cover(t.D, t.b, t.a)) == w
            and (w == 1 or t.D < t.a+t.b % t.a))


def _bound(t, beta, s, w):
    j = min(w.cost, s.cutoff(t))
    e = j+(t.error-j) % t.a
    if not _single_finish(t, beta, s) and _rigid(t, beta, s, e):
        if w.cost != e:
            raise ArithmeticError("incompatible phase obstruction")
        e += t.a
    return e


def gap_upper(A, B, u, v):
    """Upper count, with no long-width assumption. None adds no bound."""
    W, H, a, b, _ = _compact(A, B, u, v)
    upper = []
    for args in ((W, H), (H, W)):
        data = _data(*args, a, b)
        if data:
            t, _, beta, s = data
            e = _bound(t, beta, s, _winner(t, beta, s))
            upper.append((t.W*t.H-t.product-e*b)//(a*b))
    return min(upper, default=None)


def gap_plan(A, B, u, v):
    """Give an interval and a constant-size arithmetic prescription."""
    W, H, a, b, _ = _compact(A, B, u, v)
    if W < 800*a**4*b or b < 4*a**3:
        return None
    data = _data(W, H, a, b)
    if not data:
        return None
    t, alpha, beta, s = data
    w = _winner(t, beta, s)
    e = _bound(t, beta, s, w)
    upper = (W*H-t.product-e*b)//(a*b)
    direct = e > w.cost or (e == w.cost and _finish(t, beta, s, w))
    return GapPlan(t, alpha, beta, s, w, e, upper-int(not direct), upper)


def _typed(obj, cls):
    return type(obj) is cls and all(type(getattr(obj, f.name)) is f.type for f in fields(cls))


def verify_gap(A, B, u, v, n, plan):
    """Replay the arithmetic on the original five positive integers."""
    normalized(A, B, u, v, n)
    if not (_typed(plan, GapPlan) and _typed(plan.board, Strip)
            and _typed(plan.steps, Steps) and _typed(plan.move, _Way)):
        return False
    return plan == gap_plan(A, B, u, v) and n <= plan.lower


def gap_maximum(A, B, u, v, *, exhaustive=False):
    """Decide the last count on the sample promises of the gap theorem.

    An uncovered interval raises ValueError. Resource limits on the
    independent searches give SearchLimit.
    """
    plan = gap_plan(A, B, u, v)
    if plan is None:
        raise ValueError("no gap plan for this input")
    if plan.lower == plan.upper:
        return plan.lower
    found = gap_last(A, B, u, v, exhaustive=exhaustive)
    return plan.upper if found is not None else plan.lower


def gap_last(A, B, u, v, *, exhaustive=False):
    """Search for an upper-endpoint witness when the counts differ.

    Return None only after a complete exclusion. Resource limits give
    SearchLimit and a missing search promise gives ValueError.
    """
    plan = gap_plan(A, B, u, v)
    if plan is None or plan.lower == plan.upper:
        raise ValueError("one unresolved count required")
    t = plan.board
    e, limit = plan.error, plan.steps.cutoff(t)
    if e > limit+1:
        raise ValueError("unresolved gap between necessary and sufficient costs")
    flip = _compact(A, B, u, v)[4]

    def checked(boxes):
        if flip:
            boxes = tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in boxes)
        if not verify_grids(A, B, u, v, plan.upper, boxes):
            raise ArithmeticError("upper witness on original input")
        return tuple(boxes)

    if e <= limit:
        budget = Budget(None, None) if exhaustive else Budget()
        # Try the shortest congruent lengths. Failure requires a full search.
        q, d, c = ((i-1) % t.a+1 for i in (t.Q, t.D, t.b-t.D))
        seed = scan(t, e, q, d, c, _short_c(t, e), 0, budget)
        if seed is None:
            seed = find(t, e, budget)
        if seed is None:
            return None
        return checked(restore(t, e, seed))

    # The theorem forces lambda <= 1 at this requested count.
    if not exhaustive:
        raise SearchLimit("the remaining count uses the sampled-word reduction")
    q = max((t.Q-_limit(t, e))//t.a, reduce_width(t.W, t.H, t.a, t.b).removed_periods)
    width = t.W-q*t.a*t.b
    n = plan.upper-q*t.H
    r = 1+width//t.b+t.H//t.b
    cap = min(max(n, 0), 200*r**3*(r+1)**2*(6+2*r*r))
    found = best_k(width, t.H, t.a, t.b, cap) if cap else ()
    if sum(g.columns*g.rows for g in found) < n:
        return None
    if q:
        found += (Grid(width, 0, t.b, t.a, t.a*q, plan.alpha),
                  Grid(width, plan.alpha*t.a, t.a, t.b, t.b*q, plan.beta))
    return checked(found)
