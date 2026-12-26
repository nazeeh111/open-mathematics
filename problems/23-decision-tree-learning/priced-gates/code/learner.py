"""Hidden disjoint monotone formulas, from membership answers to ordinary trees.

Use learn(n, size, eps, oracle) with a positive leaf bound and exact
0 < eps < 1. The oracle receives only masks of ones. There is no formula,
rank, partition or gate information among the inputs. No speed promise
is made for a large gate with many inexpensive, unrelated children.
"""
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from functools import cache

from budget import Node, demand
from orbits import resolve
from prices import ABORT, as_list, gate
from sandwich import Missing, add, close, closures, hierarchy, inside, lists, quotient
from trees import ceil_log, summary, unfold


def lift(rows, area, x):
    """Expose the two endpoints together outside a rectangular block."""
    i = area & -area
    p = next(p for p in rows[1] if p & i)
    q = next(q for q in rows[0] if p & q == i)
    out = x | (p & ~area)
    demand(not out & q & ~area, "inconsistent exterior")
    demand(not any(not p & ~out for p in rows[1]) and
           not any(not q & out for q in rows[0]), "lifted point already covered")
    return out


def build(rows, active, ask, log_size, horizon, stats, inspect=None):
    """Work bottom-up. A gap raises Missing and restarts with a new prime."""
    closures(rows, active, ask)
    forest = hierarchy(rows, active)
    done = {}
    limit = log_size - 1
    for area, (blocks, complete) in forest.items():
        if not blocks:
            done[area] = as_list(area, ((area, 1),))
            continue
        parts = tuple(done[m] for m in blocks)
        local = inside(rows, area)
        logical = quotient(local, blocks)
        groups = None
        if complete:
            stats["complete"] += 1
        else:
            stats["prime"] += 1
            stats["max_arity"] = max(len(parts), stats["max_arity"])
            groups, missing = resolve(logical, parts, limit, stats)
            if missing is not None:
                point = lift(rows, area, missing)
                stats["gaps"] += 1
                stats["internal_gaps"] += int(area != active)
                raise Missing(ask(point), point)
        plan = gate(area, local, logical, parts, complete, limit, horizon, stats, groups)
        demand(1 <= plan.floor <= log_size and 1 <= plan.fee <= 7*log_size,
               "computed charge or fee exceeds leaf bound")
        done[area] = plan
        if inspect is not None:
            inspect(plan, local, parts, logical, complete)
    return done[active]


def discover(n, size, oracle, horizon, stats, inspect=None):
    full = (1 << n)-1
    @cache
    def ask(x):
        demand(0 <= x <= full, "non-Boolean word")
        b = oracle(x)
        demand(b in (0, 1), "non-Boolean label")
        return int(b)

    low, high = ask(0), ask(full)
    demand(low <= high, "nonmonotone corners")
    if low == high:
        stats["queries"] = ask.cache_info().misses
        return low, None
    log_size = ceil_log(size)
    known = (set(), set())
    add(known, full, ask, 1, full, size)
    while True:
        stats["rounds"] += 1
        try:
            active = close(known, full, ask, size)
            rows = lists(known)
            plan = build(rows, active, ask, log_size, horizon, stats, inspect)
        except Missing as fail:
            add(known, full, ask, *fail.args, size)
            continue
        stats.update(queries=ask.cache_info().misses, positive=len(rows[1]),
                     negative=len(rows[0]), fee=plan.fee, floor=plan.floor)
        return plan, rows


def expand(plan, depth):
    """Write individual tests. A return propagates through the call stack."""
    if isinstance(plan, int):
        return plan, Fraction(0)
    lost = 0

    def step(state):
        nonlocal lost
        left, op, pending = state
        while True:
            if isinstance(op, Node):
                if isinstance(op.bit, Node):
                    pending = (op, pending)
                    op = op.bit
                    continue
                if not left:
                    lost += 1
                    return 0
                demand(type(op.bit) is int and op.bit > 0, "invalid instruction")
                return (op.bit, (left-1, op.low, pending), (left-1, op.high, pending))
            if op == ABORT:
                demand(not left, "premature abort")
                lost += 1
                return 0
            demand(op in (0, 1), "invalid return")
            if not pending:
                return op
            call, pending = pending
            op = call.high if op else call.low

    tree = unfold((depth, plan.program, None), step)
    return tree, Fraction(lost, 1 << depth)


def ratio(x):
    """Format an exact probability even with many thousands of digits."""
    if x.denominator == 1:
        return str(Decimal(x.numerator))
    return f"{Decimal(x.numerator)}/{Decimal(x.denominator)}"


def learn(n, size, eps, oracle, *, shorten=False):
    eps = Fraction(eps)
    demand(n >= 0 and size >= 1 and 0 < eps < 1, "invalid input")
    horizon = min(n, 3 * (7*ceil_log(size) + ceil_log(1/eps)))
    stats = Counter()
    plan, _ = discover(n, size, oracle, horizon, stats)
    tree, loss = expand(plan, horizon)
    demand(loss <= eps and (not loss or horizon < n), "accuracy or full cutoff")
    limit = horizon
    if shorten:
        lo = -1
        while lo + 1 < limit:
            mid = (lo + limit)//2
            trial, gap_mass = expand(plan, mid)
            if gap_mass <= eps:
                limit, tree, loss = mid, trial, gap_mass
            else:
                lo = mid
    count, depth = summary(tree)
    return tree, dict(stats, horizon=horizon, cutoff=limit, leaves=count,
                      depth=depth, unfinished=ratio(loss))
