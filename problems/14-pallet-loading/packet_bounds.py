"""Projected column samples and matched intervals for binary pallet loading.

bounds returns a certified upper count and, at sufficient width, a packing.
The two counts can differ outside the exact range. Grid access works with
the original axis order in gcd-normalized coordinates.
"""
from dataclasses import dataclass, replace

from cyclic import Grid, normalized
from distant import _compact
from exchanges import Exchanges, _Allocation, _Move
from packet_cost import Demand, Packets, _record


@dataclass(frozen=True)
class _Division(_Allocation):
    bands: tuple       # (start, end, positive, negative) per constant piece
    cancel: int
    first: int
    begin: int
    rest: int

    def prefix(self, j):
        if not j:
            return 0, 0
        p = q = self.cancel
        for lo, hi, pos, neg in self.bands:
            t = max(0, min(hi, j)-lo)
            p += t*pos
            q += t*neg
        return p, q

    def transferred(self, j, plus, minus):
        # The initial phase is the left packet width reduced modulo a.
        return super().transferred(j, plus, minus)-(self.begin if j < self.first else self.rest)


def _division(plan, P, Q):
    a, b, B, packets = plan.a, plan.b, plan.beta, plan.packets
    if plan.extra:
        # A full signed shift may leave slack at the right edge.
        h = b//a if plan.extra < 0 else -(b//a+1)
        c = (B*(plan.W % a)+plan.delta-plan.e)//a-h
        return _Allocation(a, plan.W % a, B, c, P, Q)
    runs = [((plan.W-(l+r)*b) % a, i, j)
            for i, j, l, r in packets.portions(B)]
    C, rem = divmod(sum(r*(j-i) for r, i, j in runs)+P-Q, a)
    if rem:
        raise ArithmeticError("inconsistent band residues")
    take = max(0, min(B, C))
    more = C-take
    bands = []
    for r, i, j in sorted(runs, reverse=True):
        cut = i+min(j-i, take)
        take -= cut-i
        for l, h, amount in ((i, cut, a-r), (cut, j, -r)):
            if l < h and l == 0 and more:
                z = amount+a*more
                bands.append((0, 1, max(z, 0), max(-z, 0)))
                l = 1
            if l < h:
                bands.append((l, h, max(amount, 0), max(-amount, 0)))
    cancel = P-sum((h-l)*p for l, h, p, _ in bands)
    if cancel < 0 or cancel != Q-sum((h-l)*q for l, h, _, q in bands):
        raise ArithmeticError("insufficient signed supply")
    return _Division(a, 0, B, C, P, Q, tuple(bands), cancel, packets.left,
                     (packets.whole+packets.copies)*b % a, packets.whole*b % a)


@dataclass(frozen=True)
class _Body(Exchanges):
    """The group-exchange schedule, with an optional preliminary full shift."""
    extra: int = 0
    residual: int = 0
    division: object = None

    @property
    def error(self):
        return self.residual

    @property
    def moves(self):
        return super().moves+abs(self.extra)

    def _allocation(self):
        return self.division

    def _move(self, i):
        if not self.extra:
            return super()._move(i)
        if not i:
            return _Move(0, self.D+int(self.extra > 0), self.extra*self.b,
                         0, 0, 0, 0)
        z = super()._move(i-1)
        return replace(z, plus=z.plus+self.b*(self.extra > 0),
                       minus=z.minus+self.b*(self.extra < 0))


@dataclass(frozen=True)
class Plan:
    W: int
    H: int
    a: int
    b: int
    alpha: int
    beta: int
    sign: int
    e: int
    extra: int
    packets: Packets
    transpose: bool

    @property
    def delta(self):
        return self.W % self.b if self.sign > 0 else -2*(self.b-self.W % self.b)

    @property
    def count(self):
        q = self.W//self.b+int(self.sign < 0)
        c = (self.beta*(self.W % self.a)+self.delta-self.e)//self.a
        return q*self.alpha+(self.W//self.a)*self.beta+c

    @property
    def v(self):
        return min(self.alpha-self.b//self.a, self.a*self.beta)

    @property
    def moves(self):
        return (4*self.v if self.sign > 0 else 2*self.v+3)+abs(self.extra)

    @property
    def width_needed(self):
        return ((self.moves+1)*(8*self.beta+4)+1)*self.a*self.b

    def _body(self):
        mu = self.packets.cost(self.a, self.b, self.beta)
        residual = 0 if self.extra else self.e-mu
        P = (self.v*(residual+max(0, self.delta))
             + self.b*(self.extra > 0))
        Q = P-self.delta+residual-self.extra*self.b
        return _Body(self.W-self.a*self.b, self.H, self.a, self.b,
                     self.alpha, self.beta, "high" if self.sign > 0 else "low",
                     0, 0, False, self.extra, residual, _division(self, P, Q))

    def grid_at(self, i, part, run):
        """Slot in move i as in Exchanges. For i=moves use run 0
        and part 0, 1 or 2 for the whole, left or right grid. Empty slots
        return None.
        """
        return self._grid(self._body(), i, part, run)

    def _grid(self, body, i, part, run):
        def orient(x, y, w, h, cols, rows):
            if self.transpose:
                return Grid(y, x, h, w, rows, cols)
            return Grid(x, y, w, h, cols, rows)

        u, a, b = self.packets, self.a, self.b
        pos = u.left-u.shared
        if i == self.moves:
            if not (all(type(x) is int for x in (i, part, run))
                    and part in (0, 1, 2) and run == 0):
                raise IndexError((i, part, run))
            if part == 0 and u.whole:
                return orient(0, self.alpha*a, b, a, u.whole, self.beta*b//a)
            if part == 1 and u.left:
                return orient(u.whole*b, self.alpha*a, b, a, u.copies, u.left*b//a)
            if part == 2 and u.right:
                return orient(self.W-b, self.alpha*a+pos*b, b, a, 1, u.right*b//a)
            return None
        g = body.grid_at(i, part, run)
        if g is None:
            return None
        # Translate the schedule by ab. Extend the first runs back to the
        # left boundary or its packet, and stop the last runs at the right one.
        x = g.x+a*b
        end = x+g.w*g.columns
        j = part-3
        if i == 0 and run == 0:
            x = b*(u.whole + u.copies*(j < u.left)) if j >= 0 else 0
        if i+1 == self.moves and run == 4 and pos <= j < pos+u.right:
            end = self.W-b
        if end <= x or (end-x) % g.w:
            raise ArithmeticError("invalid end run")
        return orient(x, g.y, g.w, g.h, (end-x)//g.w, g.rows)

    def grids(self):
        """Stream the layout for independent replay on affordable inputs."""
        body = self._body()
        for i in range(self.moves):
            for p in range(self.beta+3):
                for k in range(1 if p == 0 else 2*self.beta+1 if p < 3 else 5):
                    g = self._grid(body, i, p, k)
                    if g:
                        yield g
        for p in range(3):
            g = self.grid_at(self.moves, p, 0)
            if g:
                yield g


def _strip(W, H, a, b, flip=False):
    """Return a proved upper bound and a possibly wider construction rule."""
    if not 4 <= a < b <= W:
        return None, None
    beta = H*pow(b, -1, a) % a
    alpha = (H-beta*b)//a
    d, lam = divmod(b, a)
    k = alpha-d
    if not (2 <= beta < a and 1 <= k <= d):
        return None, None

    def option(sign):
        delta = W % b if sign > 0 else -2*(b-W % b)
        e = (beta*(W % a)+delta) % a
        return Plan(W, H, a, b, alpha, beta, sign, e, 0, Packets(), flip)

    plus, minus = option(1), option(-1)
    bound = max(plus.count, minus.count)

    def direct(p):
        c = (beta*(W % a)+p.delta-p.e)//a
        shift = p.v*max(0, p.delta)
        price = a-W % a
        if (p.e <= b and price*c <= k*(max(0, p.delta)+p.e)):
            return p
        if lam <= p.e < lam+a and price*(c-d) <= shift:
            return replace(p, extra=-1)
        if a-lam <= p.e < 2*a-lam and price*(c+d+1) <= shift+b:
            return replace(p, extra=1)
        return None

    # Test each maximizing row. In a tie the residue table of an actual
    # packing need agree with just one row. Exclusion must cover both.
    reject = True
    lower = None
    for plan in (plus, minus):
        if plan.count != bound:
            continue
        ready = direct(plan)
        if ready is not None:
            return bound, ready
        if plan.e >= min(lam, a-lam):
            reject = False
            continue
        demand = Demand(a, b, beta, k, W % a, plan.delta, plan.e)
        groups, conclusive = demand.search()
        if groups is not None:
            return bound, replace(plan, packets=groups)
        reject = reject and conclusive
        if lower is None:
            lower = direct(replace(plan, e=plan.e+a))
    return bound-int(reject), lower


def bounds(A, B, u, v):
    """Return (upper, plan) on the original input, either possibly None."""
    W, H, a, b, flip = _compact(A, B, u, v)
    upper = best = None
    for w, h, tr in ((W, H, flip), (H, W, not flip)):
        limit, p = _strip(w, h, a, b, tr)
        if limit is None:
            continue
        upper = limit if upper is None else min(upper, limit)
        if p is not None and p.width_needed <= w and (best is None or p.count > best.count):
            best = p
    return upper, best


def verify(A, B, u, v, n, plan):
    """Recompute the normalized rule, including its width and count, without grids."""
    normalized(A, B, u, v, n)
    if not _record(plan, Plan) or not _record(plan.packets, Packets):
        return False
    return plan == bounds(A, B, u, v)[1] and n <= plan.count


def edge_grids(A, B, u, v):
    """An exact two- or three-grid construction with no strip length threshold."""
    W, H, a, b, flip = _compact(A, B, u, v)
    if not 5 <= a < b:
        return None
    z = pow(b, -1, a)
    if not 2 <= z <= a-2:
        return None
    alpha = b//a+1
    for w, h, turn in ((W, H, flip), (H, W, not flip)):
        beta, rem = divmod(h-alpha*a, b)
        if rem or not 2 <= beta < a or w % b or beta*(w % a) != a+1:
            continue
        rows = [Grid(0, 0, b, a, w//b, alpha)]
        if z == beta:
            rows.append(Grid(0, alpha*a, b, a, 1, beta*b//a))
            if w > b:
                rows.append(Grid(b, alpha*a, a, b, (w-b)//a, beta))
        else:
            rows.append(Grid(0, alpha*a, a, b, w//a, beta))
        if turn:
            return [Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in rows]
        return rows


def four_grids(A, B, u, v):
    """A sharp four-grid packing. The number of forced groups may grow."""
    W, H, a, b, flip = _compact(A, B, u, v)
    if not 4 <= a < b:
        return None
    d, lam = divmod(b, a)
    for w, h, tr in ((W, H, flip), (H, W, not flip)):
        if w < b:
            continue
        beta = h*pow(b, -1, a) % a
        alpha = (h-beta*b)//a
        k = alpha-d
        if not (2 <= beta < a and 1 <= k <= d):
            continue
        q = w//b+1
        D = q*b-w
        r = w % a
        bars = r//lam
        if not (1 <= bars < q and D <= bars*lam):
            continue
        c, e = divmod(beta*r-2*D, a)
        levels = (beta-2)*lam//a
        if (c-1 != bars*levels or D+e >= alpha*a-b
                or e >= min(lam, a-lam)):
            continue
        if not Demand(a, b, beta, k, r, -2*D, e).separated_arcs():
            continue
        # Four rectangular grids meet around the central gap.
        rows = [Grid(0, 0, b, a, q-bars, alpha),
                Grid((q-bars)*b, 0, a, b, bars*d, 2),
                Grid(w-bars*b, 2*b, b, a, bars, (beta-2)*d+alpha+levels),
                Grid(0, alpha*a, a, b, w//a-bars*d, beta)]
        if tr:
            return [Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in rows]
        return rows
    return None


def level_grids(A, B, u, v):
    """Sharp grids on a multiple of b, checked without a long-strip threshold."""
    W, H, a, b, flip = _compact(A, B, u, v)
    if not 4 <= a < b:
        return None
    d, lam = divmod(b, a)
    for w, h, tr in ((W, H, flip), (H, W, not flip)):
        if w < b or w % b:
            continue
        beta = h*pow(b, -1, a) % a
        alpha = (h-beta*b)//a
        k = alpha-d
        if not (2 <= beta < a and 1 <= k <= d):
            continue
        q, r = w//b, w % a
        bars = r//lam
        c, e = divmod(beta*r, a)
        levels = beta*lam//a
        if not (1 <= bars <= q and c-1 == bars*levels and e < min(lam, a-lam)):
            continue
        if not Demand(a, b, beta, k, r, 0, e).separated_arcs():
            continue
        rows = [Grid(0, 0, b, a, q, alpha),
                Grid(0, alpha*a, b, a, bars, beta*d+levels)]
        if bars < q:
            rows.append(Grid(bars*b, alpha*a, a, b, w//a-bars*d, beta))
        if tr:
            return [Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in rows]
        return rows
    return None
