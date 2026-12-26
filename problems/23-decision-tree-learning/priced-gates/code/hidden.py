"""Repeatedly refine real hidden formulas. Check the cap, copied output and error."""
from collections import Counter
from fractions import Fraction
from math import comb
import json

from budget import demand, gap, separator
from learner import discover, expand, learn
from prices import optimize
from trees import ceil_log, leaves, predict, summary


def address(width, block, threshold, dual=False):
    """One selected center activates its data, a second center forces one."""
    n = width*(block+1)
    all_bits = (1 << n)-1
    data = (1 << block)-1

    def plain(x):
        word = x >> (block*width)
        if word.bit_count() >= 2:
            return 1
        if not word:
            return 0
        return int(((x >> (block*(word.bit_length()-1))) & data).bit_count() >= threshold)

    f = (lambda x: 1-plain(x ^ all_bits)) if dual else plain
    # All singleton addresses. Unconditional leaves carry either two
    # selected controls or the all-zero control word.
    size = 1 + comb(width, 2) + width*comb(block+1, threshold)
    return n, size, f


def mistake_count(t, n, f):
    """Resolve disagreements by monotone endpoint bounds, with no sampling."""
    miss = 0
    work = 0
    for pins, ones, b in leaves(t):
        todo = [(ones, (1 << n)-1 ^ pins)]
        while todo:
            x, free = todo.pop()
            work += 1
            a, z = f(x), f(x | free)
            if a == z:
                miss += int(a != b) << free.bit_count()
            else:
                i = free & -free
                demand(a == 0 and z == 1 and i, "oracle ordering")
                todo.extend(((x, free ^ i), (x | i, free ^ i)))
    return miss, work


def audit(n, s, f, trim):
    history = []
    log = Counter()
    d = min(n, 3*(7*ceil_log(s)+3))
    def check(plan, rows, parts, logical, complete):
        if plan.area == (1 << n)-1:
            history.append([p.charge for p in parts])
    visits = set()
    def ask(x):
        demand(x not in visits and 0 <= x < 1 << n, "membership")
        visits.add(x)
        return f(x)

    program, rows = discover(n, s, ask, d, log, check)
    t, unresolved = expand(program, d)
    miss, work = mistake_count(t, n, f)
    count, depth = summary(t)
    demand(not miss and not unresolved and count == work, "complete execution")
    demand(len(visits) == log["queries"] and sum(map(len, rows)) <= s, "list counts")
    result = dict(n=n, size_bound=s, full_leaves=count, depth=depth, log=dict(log),
                  total_inputs=1 << n, root_charges=history[-1])
    if trim:
        smaller, report = learn(n, s, Fraction(1, 4), f, shorten=True)
        wrong, checked = mistake_count(smaller, n, f)
        demand(0 < Fraction(wrong, 1 << n) <= Fraction(report["unfinished"]) <= Fraction(1, 4),
               "nontrivial shortening")
        demand(checked > report["leaves"] and report["cutoff"] < depth, "no unfinished leaf")
        demand(report["queries"] == len(visits), "extra membership calls")
        if n <= 18:
            demand(wrong == sum(f(x) != predict(smaller, x) for x in range(1 << n)), "cutoff recount")
        result["short"] = {k:report[k] for k in ("cutoff", "leaves", "unfinished")}
        result["short"].update(errors=wrong, checks=checked)
    return result


def plan_comparison():
    """Use the exact children to test a legal cap against both extremes."""
    n, s, f = address(3, 5, 3)
    parent = []
    def keep(plan, rows, parts, logical, complete):
        if plan.area.bit_count() == n:
            parent.append((logical, parts))
    horizon = n
    discover(n, s, f, horizon, Counter(), keep)
    logical, parts = parent[-1]
    total = sum(p.charge for p in parts)
    limit = ceil_log(s)-1
    demand(limit < total, "inactive cap")
    seen = []
    for budget in (0, limit, total):
        current = Counter()
        t = separator(logical, parts, budget, current)
        q = optimize(logical, parts, budget, n, current)
        if budget == 0:
            demand(t is None and q is None, "unaffordable state treated as abort")
        else:
            demand(t is not None and gap(t, logical, parts, current) is None and q is not None,
                   "valid plan rejected")
        seen.append(dict(limit=budget, fee=q[0] if q is not None else None, **current))
    demand(seen[1]["fee"] == seen[2]["fee"] and
           seen[1]["plan_states"] < seen[2]["plan_states"], "expected pruning")
    # Keep a witnessed but incomplete pair on the same logical slots.
    # The sole missing input has all control bits low and all data high.
    controls = sum(p.area & -p.area for p in parts if not p.charge)
    demand(controls in logical[0], "missing all-control row")
    partial = tuple(z for z in logical[0] if z != controls), logical[1]
    current = Counter()
    sep = separator(partial, parts, limit, current)
    demand(sep is not None and current["separator_cuts"], "no cuts at an open gate")
    point = gap(sep, partial, parts, current)
    demand(point == sum(p.area for p in parts if p.charge) and not f(point), "lost gap")
    return seen, dict(limit=limit, word=point, label=f(point), **current)


def run():
    tests = []
    for dual in (False, True):
        result = audit(*address(3, 5, 3, dual), True)
        log = result["log"]
        demand(log["plan_cuts"] and log["separator_cuts"], "inactive price budget")
        tests.append(result)
    tests.append(audit(*address(4, 3, 2), False))
    limits, partial = plan_comparison()
    return dict(oracles=tests, injected_limits=limits, incomplete=partial)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
