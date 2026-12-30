"""Two terminal inequalities for weighted row schedules with f <= s.

The public functions thresholds and decide use five original input fields.
All arithmetic is integral. Witnesses have cover_bounds.Plan format.
"""

from typing import NamedTuple

import cover_bounds


class Exit(NamedTuple):
    depth: int
    k: int
    e: int
    Q: int
    R: int
    C: int

    def limits(self, f, t):
        """Upper bounds on c=t-d at integral peak d, in theorem order."""
        k, e, Q, R = self.k, self.e, self.Q, self.R
        a = Q - R
        return (
            (Q * f + R) * t // (Q * (k * f - e + 1)),
            (a * f - Q) * t // (a * (k * f - e) - k * Q + R),
        )


def terminal(f, s):
    """Return a negative-exit tuple or None if the elementary count is sharp."""
    if cover_bounds.exact(f, s):
        return None
    k, e = cover_bounds.parameters(f, s)
    Q, R, C = k, 1, 0
    depth = 0
    while f * R < Q * e:
        Q, R, C = k * Q - R, Q, R
        depth += 1
    return Exit(depth, k, e, Q, R, C)


def budget(f, s, t):
    """Necessary number of simultaneous tall packets on the tall wider sign."""
    old = cover_bounds.necessary(f, s, t)
    entry = terminal(f, s)
    if entry is None:
        return old
    c1, c2 = entry.limits(f, t)
    return max(old, t - c1, t - c2)


class Estimate(NamedTuple):
    plan: cover_bounds.Plan
    lower: int
    upper: int


def thresholds(W, H, a, b, n):
    """All recognized width intervals, in the indicated original wall order."""
    out = []
    for plan in cover_bounds.thresholds(W, H, a, b, n):
        lower = plan.lower
        if plan.delta > 0:
            cost = budget(plan.f, plan.s, plan.t)
            next_row = (plan.b + pow(plan.q, -1, plan.p) * plan.delta) // plan.p
            lower = plan.base + min(next_row, cost * plan.delta)
        out.append(Estimate(plan, lower, plan.upper))
    return tuple(out)


def decide(W, H, a, b, n):
    """Return a cover_bounds.Decision, or None on a remaining interval."""
    for p, lo, hi in thresholds(W, H, a, b, n):
        width = H if p.transpose else W
        if width < lo:
            return cover_bounds.Decision(False, None, n - 1)
        if width >= hi:
            if not cover_bounds.verify(W, H, a, b, n, p):
                raise ArithmeticError("invalid positive certificate")
            return cover_bounds.Decision(True, p, None)
    return None
