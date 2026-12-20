"""Exact phase decisions and sharp upper counts for long-strip classes.

All public calls take the original wall and tile lengths. upper() can
exclude an endpoint even for short boards. A plan is given only when
the arithmetic and an indexed construction prove the same optimum.
"""
from dataclasses import dataclass, fields

from arc_schedule import Schedule, circle_grids
from band_geometry import Batch, Exchange, Gap
from band_walk import route
from cyclic import Grid, normalized, verify_grids
from distant import _compact
from gap_return import _data as gap_data, _bound, _choices, _winner
from per_pass import Traversals, passes, schedule
from turns import _bridge, _min_residue, _parts, _terms, circle


@dataclass(frozen=True)
class Plan:
    W: int
    H: int
    a: int
    b: int
    sign: int
    alpha: int
    beta: int
    error: int
    count: int
    method: str


def _count(t, e):
    return (t.W*t.H-t.product-t.b*e)//(t.a*t.b)


def _forced(t, beta):
    """Return (proved lower error, endpoint construction or None).

    The three possible reasons to exclude the uncorrected endpoint
    are a tight slope, an exact two-budget test and a pass obstruction.
    """
    a, b, D, F, s = t.a, t.b, t.D, t.F, t.sign
    m = t.S-beta
    if (not 0 < beta < a or not 1 <= m <= a or not D or not F
            or D+F >= b):
        return None
    L, k = _min_residue(-s*b, 0, a, 1, beta)
    if m*L == k*F and (s < 0 or m <= beta or D < a):
        # Every nonzero deviation has the same sign and is a
        # multiple of k. The minimum pair is primitive.
        if m % k:
            raise ArithmeticError("nonintegral slope multiplicity")
        if t.error:
            return t.error, None
        q = m//k
        N, P = (q*D, 0) if s < 0 else (0, q*D)
        if route(a, beta, k, k, N, P, t.W % a) is None:
            return a, None
        groups = (Batch((k*b+s*L)//a, q, s*D),)
        return 0, ("one size", Exchange(t, beta, k, k, groups))

    if m*L > k*F and beta < m:
        tau, z = _min_residue(s*b, 0, a, 1, m-1 if s < 0 else beta)
        if z > beta or s > 0 and D >= a:
            return None
        q, u = divmod(m*tau+z*F, a)
        h, v = divmod(m*L-k*F, a)
        if u or v or min(q, h) <= 0 or z*L+k*tau != a:
            raise ArithmeticError("inconsistent sample minima")
        T = h*tau
        if T >= min(D, b-D-F) or s > 0 and T >= a-D:
            return None
        floor = T+1 if s < 0 else _min_residue(-b, 0, a, 1, m)[0]
        if floor < T:
            return None
        e = T+(t.error-T) % a
        if e != T:
            return e, None
        if s < 0:
            n, r, N, P = k, z, q*D, h*(b-D)
        else:
            n, r, N, P = z, k, h*(b-D), q*D
        if floor == T and q == 1 and (b+D) % a == 0 and t.W % a == 0:
            return T, ("full gap", _FullGap(t, beta))
        if route(a, beta, n, r, N, P, t.W % a) is not None:
            groups = (Batch((k*b+s*L)//a, q, s*D),
                      Batch((z*b-s*tau)//a, h, -s*(b-D)))
            return T, ("two sizes", Exchange(t, beta, n, r, groups))
        if floor == T and q != 1:
            return T, None
        return T+a, None

    if t.error:
        return (t.error, None) if F >= m*(-s*b % a) else None
    test = passes(t, beta)
    if test is None:
        return None
    if not test.possible(t):
        return a, None
    return 0, ("passes", schedule(t, test))


class _FullGap:
    def __init__(self, t, beta):
        m, v = t.S-beta, t.b+t.D
        self.board = t
        self.frames = 1
        self.required = v
        self.boxes = tuple(g for g in (
            Grid(0, 0, t.a, t.b, v//t.a, m),
            Grid(v, 0, t.b, t.a, (t.W-v)//t.b, (t.H-beta*t.b)//t.a),
            Grid(0, t.H-beta*t.b, t.a, t.b, t.W//t.a, beta)
        ) if g.columns)
        self.count = sum(g.columns*g.rows for g in self.boxes)

    def frame(self, i):
        if type(i) is not int or i != 0:
            raise IndexError(i)
        return self.boxes

    replay = Exchange.replay


def _optional(t, beta):
    """Other constructions. Failure here is never used for exclusion."""
    a, b, W, H, D = t.a, t.b, t.W, t.H, t.D
    if t.sign < 0:
        data = gap_data(W, H, a, b)
        if data:
            _, _, _, s = data
            limit = _bound(t, beta, s, _winner(t, beta, s))
            K = (s.k*b-s.L)//a
            R = (s.z*b+s.tau)//a
            for w in _choices(t, s):
                if w.cost != limit or w.kind not in ("mixed", "pair"):
                    continue
                kw = {}
                if w.kind == "mixed":
                    groups = (Batch(K, s.q+s.copies, -D),
                              Batch(R-s.c*K, s.layers, b-D))
                else:
                    d = s.shared
                    x, y = (D-w.index*b) % a, (D-w.copies*b) % a
                    left, right = w.index*b-D+x, w.copies*b-D+y
                    groups = (Batch(K, s.copies, -x),
                              Batch(R-s.c*K, s.layers, D-x-y),
                              Batch(K, d, -y))
                    if s.q > d:
                        groups += (Batch(K, s.q-d, -D),)
                    kw = dict(opening=Gap(0, 2, left, s.height),
                              closing=Gap(1, 3, right, s.height-(s.copies-d)*s.k))
                g = _optional_exchange(t, beta, s.k, s.r, groups, **kw)
                if g is not None:
                    return limit, ("gap "+w.kind, g)
    elif (D >= a and not t.error and t.F and D+t.F <= b
          and 1 <= beta < t.S-beta < a):
        for w in _terms(t, beta) or ():
            if w.kind != "bridge":
                continue
            terms = _bridge(t, beta, w)
            groups = tuple(Batch(r, q, d) for _, r, d, q in terms)
            v = [k*q for k, _, _, q in terms]
            g = _optional_exchange(t, beta, w.span, w.index, groups,
                                   opening=Gap(0, 2, D-D % a, v[0]+v[1]),
                                   closing=Gap(1, 3, a, v[1]+v[2]))
            if g is not None:
                return 0, ("two gaps", g)
    return None


def _optional_exchange(t, beta, k, r, groups, **kw):
    N = sum(max(0, -g.shift)*g.copies for g in groups)
    P = sum(max(0, g.shift)*g.copies for g in groups)
    if route(t.a, beta, k, r, N, P, t.W % t.a) is None:
        return None
    return Exchange(t, beta, k, r, groups, **kw)


def _input(W, H, a, b):
    if not 4 <= a < b <= min(H, W):
        return None
    data = _parts(W, H, a, b)
    if data is not None and 0 < data[2] < a:
        return data
    return None


def upper(A, B, u, v):
    """Return an upper bound for either choice of the width axis."""
    W, H, a, b, _ = _compact(A, B, u, v)
    out = []
    for w, h in ((W, H), (H, W)):
        data = _input(w, h, a, b)
        if data:
            t, _, beta = data
            forced = _forced(t, beta)
            if forced:
                out.append(_count(t, forced[0]))
    return min(out, default=None)


def _make(A, B, u, v):
    W, H, a, b, flip = _compact(A, B, u, v)
    main = _oriented(A, B, u, v, W, H, a, b, flip)
    if main:
        return main
    # A single filled gap has no large-width condition.
    if H < W and H % a == 0 and (b+H % b) % a == 0:
        return _oriented(A, B, u, v, H, W, a, b, not flip)
    return None


def _oriented(A, B, u, v, W, H, a, b, flip):
    data = _input(W, H, a, b)
    if not data:
        return None
    t, alpha, beta = data
    m = t.S-beta

    def finish(e, name, layout):
        if layout is not None:
            if layout.required > t.W:
                return None
            if layout.count != _count(t, e):
                raise ArithmeticError("inconsistent count")
        return Plan(W, H, a, b, t.sign, alpha, beta, e, _count(t, e), name), layout, flip

    forced = _forced(t, beta)
    if forced:
        e, direct = forced
        if direct is not None:
            got = finish(e, *direct)
            if got:
                return got
        if W < H:
            return None
        if (e > 0 and -t.sign*b % a == 1 and t.F >= m and alpha >= (b+t.sign)//a
                and e*b+m*t.D >= beta*(-t.sign*W % a)):
            got = finish(e, "full traversals", Traversals(t, beta, e))
            if got:
                return got
        earlier = circle(A, B, u, v)
        if earlier and earlier.lower == _count(t, e):
            return finish(e, "circle", None)
    optional = _optional(t, beta) if W >= H else None
    if optional:
        return finish(optional[0], *optional[1])
    return None


def optimum_plan(A, B, u, v):
    result = _make(A, B, u, v)
    return result[0] if result else None


def verify_plan(A, B, u, v, n, plan):
    """Reconstruct the plan, without visiting its frames or individual tiles."""
    normalized(A, B, u, v, n)
    if (type(plan) is not Plan or
            any(type(getattr(plan, f.name)) is not f.type for f in fields(Plan))):
        return False
    return plan == optimum_plan(A, B, u, v) and n <= plan.count


class PhaseSchedule:
    """Random access in normalized units and the original axis order.

    For the earlier circle fallback, the second and third indices
    address a run in one part of a frame. Otherwise there is a single
    part whose runs are the grids of that frame.
    """
    def __init__(self, A, B, u, v):
        out = _make(A, B, u, v)
        if not out:
            raise ValueError("no certified optimum")
        self.plan, self.layout, self.flip = out
        self.count = self.plan.count
        self.prior = Schedule(A, B, u, v) if self.layout is None else None
        self.frames = self.prior.moves+1 if self.prior else self.layout.frames

    def parts(self, i):
        if type(i) is not int or not 0 <= i < self.frames:
            raise IndexError(i)
        return self.prior.parts(i) if self.prior else 1

    def runs(self, i, j=0):
        if type(j) is not int or not 0 <= j < self.parts(i):
            raise IndexError(j)
        return self.prior.runs(i, j) if self.prior else len(self.layout.frame(i))

    def grid_at(self, i, j, k):
        if type(k) is not int or not 0 <= k < self.runs(i, j):
            raise IndexError(k)
        if self.prior:
            return self.prior.grid_at(i, j, k)
        g = self.layout.frame(i)[k]
        if self.flip:
            return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)
        return g


def grids(A, B, u, v, *, max_slots=20000):
    """Expand small examples separately and run the flat-grid checker."""
    sch = PhaseSchedule(A, B, u, v)
    if sch.prior:
        return circle_grids(A, B, u, v, max_slots=max_slots)
    return sch.layout.replay(A, B, u, v, sch.flip, max_slots)

def eight_grids(A, B, u, v):
    """Sharp optima at width (13+7*j)*b-4 and height 8*b-1.

    Here a=7 and b=7*d+3 for d>=1. Use at most eight grids before
    the extension by j full periods, then two more for the extension.
    """
    W, H, a, b, flip = _compact(A, B, u, v)
    if not (a == 7 and b >= 10 and b % 7 == 3 and H == 8*b-1):
        return None
    j, rem = divmod(W+4-13*b, 7*b)
    if rem or j < 0:
        return None
    d = b//7
    R, K = 2*d+1, 3*d+1
    out = [Grid(0, 0, b, 7, 11, R), Grid(0, 7*R, b, 7, 6, K),
           Grid(0, 7*(K+R), 7, b, 6*d+2, 3),
           Grid(6*b-4, 7*R+3*b, b, 7, 7, K),
           Grid(6*b, 7*R, 7, b, 6*d+2, 2),
           Grid(6*b, 7*R+2*b, 7, b, b-1, 1),
           Grid(12*b-4, 2*b, b, 7, 1, R),
           Grid(11*b, 0, 7, b, 2*d, 2)]
    if j:
        out.extend((Grid(13*b-4, 0, b, 7, 7*j, K+R),
                    Grid(13*b-4, 7*(K+R), 7, b, b*j, 3)))
    if flip:
        out = [Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in out]
    count = 104*d+37+j*H
    if not verify_grids(A, B, u, v, count, out) or count != upper(A, B, u, v):
        raise ArithmeticError("failed to restore the eight grids")
    return tuple(out)
