"""Polynomial-bit optimum certificates for two ranges of height sums.

Lengths are supplied before scaling or compaction. A failed equality
test can still give a sharp upper bound on a short pallet. A width
shortfall alone never causes rejection.
"""
from dataclasses import dataclass, fields

from arc_schedule import Schedule as CircleSchedule, circle_grids
from cyclic import Grid, normalized, verify_grids
from distant import _compact
from four import packing_bounds
from mixed_strip import SearchLimit
from ordered_columns import Ordered, six_grids, threshold
from paired_pass import equality, target
from phase_bounds import PhaseSchedule, optimum_plan as phase_plan, grids as phase_grids
from signed_bands import signs
from three import optimum
from turns import circle


@dataclass(frozen=True)
class Plan:
    W: int
    H: int
    a: int
    b: int
    sign: int
    method: str
    count: int


def _test(W, H, a, b):
    """Each result records a minimizing sign and a necessary condition.
    A true result also specifies a construction for sufficient width.
    """
    for t in signs(W, H, a, b):
        if t.error:
            continue
        p = target(W, H, a, b, t.sign)
        if p:
            yield t, p.kind(), p
            continue
        o = threshold(W, H, a, b) if t.sign > 0 else None
        if o:
            yield t, "order" if o.h >= o.minimum else None, o
            continue
        yield t, "unknown", None


def upper(A, B, u, v):
    """An extra upper count when all possible equality signs are excluded."""
    W, H, a, b, _ = _compact(A, B, u, v)
    for w, h in ((W, H), (H, W)):
        entries = list(_test(w, h, a, b))
        if entries and all(method is None for _, method, _ in entries):
            return entries[0][0].upper-1
    return None


def _make(A, B, u, v):
    W, H, a, b, flip = _compact(A, B, u, v)
    if not 4 <= a < b <= H:
        return None
    base = six_grids(A, B, u, v)
    if base:
        return Plan(W, H, a, b, 1, "six grids", optimum(base)), base, False

    for w, h, axis in ((W, H, flip), (H, W, not flip)):
        for t, kind, data in _test(w, h, a, b):
            if not kind or kind == "unknown":
                continue
            layout = Ordered(data) if kind == "order" else equality(data)
            if layout.required <= w:
                if layout.count != t.upper:
                    raise ArithmeticError("incorrect unrounded count")
                return Plan(w, h, a, b, t.sign, kind, t.upper), layout, axis

    U = a*(H*pow(a, -1, b) % b)
    beta = (H-U)//b
    if not (0 <= beta < a and (2*b < U < 3*b or
            (3*b < U < 4*b and beta >= 1 and W % b == 1 and H % b+1 < b))):
        return None
    if beta <= 1 and U < 3*b:
        high, small = packing_bounds(A, B, u, v)
        if type(small) is tuple and high == optimum(small):
            return Plan(W, H, a, b, 0, "short height", high), small, False
        return None
    prior = circle(A, B, u, v)
    if prior is not None:
        if prior.lower == prior.upper or upper(A, B, u, v) == prior.lower:
            return Plan(W, H, a, b, prior.sign, "circle", prior.lower), None, flip
    tight = phase_plan(A, B, u, v)
    if tight:
        return Plan(W, H, a, b, tight.sign, "two slopes", tight.count), None, flip
    return None


def optimum_plan(A, B, u, v):
    result = _make(A, B, u, v)
    return result[0] if result else None


def verify_plan(A, B, u, v, n, plan):
    normalized(A, B, u, v, n)
    if (type(plan) is not Plan or
            any(type(getattr(plan, f.name)) is not f.type for f in fields(Plan))):
        return False
    return plan == optimum_plan(A, B, u, v) and n <= plan.count


class PassSchedule:
    """Direct access by grid slot, in normalized units and original axis order.

    Iterate using frames, parts(i) and runs(i, j) only for a bounded
    replay. The delegated circle construction can have empty slots,
    returned as None. Omit them when collecting the actual grids.
    """
    def __init__(self, A, B, u, v):
        out = _make(A, B, u, v)
        if not out:
            raise ValueError("no certified optimum")
        self.plan, self.layout, self.flip = out
        self.count = self.plan.count
        self.prior = None
        if self.plan.method == "circle":
            self.prior = CircleSchedule(A, B, u, v)
            self.frames = self.prior.moves+1
        elif self.plan.method == "two slopes":
            self.prior = PhaseSchedule(A, B, u, v)
            self.frames = self.prior.frames
        elif type(self.layout) is tuple:
            self.frames = 1
        else:
            self.frames = self.layout.frames

    def parts(self, i):
        if type(i) is not int or not 0 <= i < self.frames:
            raise IndexError(i)
        return self.prior.parts(i) if self.prior else 1

    def runs(self, i, j=0):
        if type(j) is not int or not 0 <= j < self.parts(i):
            raise IndexError(j)
        if self.prior:
            return self.prior.runs(i, j)
        if type(self.layout) is tuple:
            return len(self.layout)
        return len(self.layout.frame(i))

    def grid_at(self, i, j, k):
        """A Grid, or None for padding in a delegated schedule."""
        if type(k) is not int or not 0 <= k < self.runs(i, j):
            raise IndexError(k)
        if self.prior:
            return self.prior.grid_at(i, j, k)
        if type(self.layout) is tuple:
            return self.layout[k]
        g = self.layout.frame(i)[k]
        return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) if self.flip else g


def grids(A, B, u, v, *, max_slots=20000):
    """Optional flat replay. This is separate from verifying the short plan."""
    sch = PassSchedule(A, B, u, v)
    if sch.plan.method == "circle":
        return circle_grids(A, B, u, v, max_slots=max_slots)
    if sch.plan.method == "two slopes":
        return phase_grids(A, B, u, v, max_slots=max_slots)
    if type(sch.layout) is tuple:
        if max_slots is not None:
            if type(max_slots) is not int or max_slots < 0:
                raise ValueError("invalid slot limit")
            if len(sch.layout) > max_slots:
                raise SearchLimit("too many grids")
        if not verify_grids(A, B, u, v, sch.count, sch.layout):
            raise ArithmeticError("flat replay failed")
        return sch.layout
    return sch.layout.replay(A, B, u, v, sch.flip, max_slots)
