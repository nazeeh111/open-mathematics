"""Independent rank minimization and membership tests for mixed gates."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import json

from syntax import (demand, essential, flag, full, gate, rows, threshold, variable)
from checking import projections
from insertion import identify, insert
from oriented import Output, build, learn, prepare, active
from learner import predict


def restrict(n, table, i, b):
    low = (1 << i)-1
    return sum(int(flag(table, (j & low) | (b << i) | ((j & ~low) << 1))) << j
               for j in range(1 << (n-1)))


def combine(l, r):
    # An absent label gives rank -1. It imposes no cost including at this test.
    if l == -1:
        return r
    if r == -1:
        return l
    return min(max(l, 1+r), max(1+l, r))


@lru_cache(None)
def ranks(n, table):
    """Minimum leaves, minimum rank, and two separately optimized one-sided ranks."""
    if not table:
        return 1, 0, 0, -1
    if table == full(n):
        return 1, 0, -1, 0
    opts = []
    for i in range(n):
        l = ranks(n-1, restrict(n, table, i, 0))
        r = ranks(n-1, restrict(n, table, i, 1))
        opts.append((l[0]+r[0], *(combine(l[j], r[j]) for j in (1, 2, 3))))
    return tuple(map(min, zip(*opts)))


@lru_cache(None)
def monotone(n):
    if n == 0:
        return (0, 1)
    xs = monotone(n-1)
    return tuple(a + (b << (1 << (n-1))) for a in xs for b in xs if a & b == a)


def truth(root, n):
    return sum(int(root(x)) << x for x in range(1 << n))


def replay(root, d):
    mask = root.support
    n = mask.bit_count()
    labels = [root(x) for x in rows(mask)]
    number = sum(int(b) << i for i, b in enumerate(labels))
    size, rank, a, b = ranks(n, number)
    plans = prepare(root, d)
    cap = plans[root].cost
    if rank == 1:
        demand(cap == 1)
    else:
        demand(cap <= (8*(d+1)*(rank-1) - 5*(d+1) + (d+1)*(a+b-2*(rank-1))))
    summary = Output(0, cap, n)
    tree = build(root, plans, summary)
    demand(summary.paid <= cap and size <= summary.leaves)
    demand(not summary.unfinished)
    demand(all(predict(tree, x) == b for x, b in zip(rows(mask), labels)))
    return summary.paid, rank, cap


def exact_small(n):
    cases = counts = points = 0
    variables = [variable(1 << i) for i in range(n)]
    log = Counter()
    for w in monotone(n):
        g, details = identify(n, max(3, n), lambda x: flag(w, x))
        log.update(details)
        if type(g) is bool:
            demand(w == (full(n) if g else 0))
        else:
            demand(truth(g, n) == w)
            replay(g, max(3, n))
        cases += 1
        points += 1 << n
        if not n or not essential(w, n):
            continue
        root = gate(w, variables)
        # Independently enumerate possible full-support projections.
        for u in range(1, 1 << n):
            p = u.bit_count()
            tables = {sum(int(flag(w, x | y)) << i for i, x in enumerate(rows(u)))
                      for y in rows(((1 << n)-1) ^ u)}
            expect = {v for v in tables if essential(v, p)}
            actual = projections(root, u)
            demand(actual.keys() == expect)
            for label, fixed in actual.items():
                demand(all(flag(label, i) == flag(w, x | fixed) for i, x in enumerate(rows(u))))
            counts += 1
    return dict(cases=cases, n=n, points=points, masks=counts, details=log)


def logical_rank(w, n, k):
    """Put a k-of-(2k-1) block in position zero of a small gate."""
    u = 2*k-1
    raw_n = n+u-1
    values = []
    for word in range(1 << n):
        tail = word >> 1
        vals = [flag(w, (tail << 1) | bit) for bit in (0, 1)]
        if not word & 1 and vals[0] != vals[1]:
            values.append(tail)
    full_table = sum(int(flag(w, ((x >> u) << 1) |
                        ((x & ((1 << u)-1)).bit_count() >= k))) << x
                     for x in range(1 << raw_n))
    return ranks(raw_n, full_table), values


def check_growth():
    hits = ties = noncube = prime = 0
    layers = Counter()
    for m in range(2, 5):
        for w in monotone(m):
            if not essential(w, m):
                continue
            for k in (2, 3):
                (_, r, left, right), values = logical_rank(w, m, k)
                first = (1 << (m-1))-1
                last = 0
                for value in values:
                    first &= value
                    last |= value
                cube = (1 << (first ^ last).bit_count()) == len(values)
                demand(r >= k)
                ties += r == k
                if r == k and not cube:
                    # Check the claim including the case that the selected block
                    # already has two full one-sided ranks.
                    minor = sum(int(x.bit_count() >= k) << x for x in range(1 << (2*k-1)))
                    _, r0, lo, hi = ranks(2*k-1, minor)
                    demand(r0 == k and left+right >= lo+hi+1)
                    noncube += 1
                gs = [variable(1 << j) for j in range(2*k-1)]
                gs = [threshold(k, gs)] + [variable(1 << (j+2*k-1)) for j in range(m-1)]
                f = gate(w, gs)
                paid, best, cert = replay(f, 4)
                demand(best == r)
                prime += not f.k
                layers[cert] += 1
                hits += 1
    return dict(trials=hits, rank_ties=ties, activation_lifts=noncube,
                prime_root=prime, budgets=layers)


def selector_cases():
    # The two large subtrees are never both relevant at the same selector input.
    selector = sum(int((x & 3 == 3) or (x & 5 == 5) or (x & 10 == 10)) << x
                   for x in range(16))
    v = [variable(1 << j) for j in range(12)]
    f = gate(selector, v[:2]+[threshold(4, v[2:9]), threshold(2, v[9:])])
    plan = prepare(f, 4)
    demand(plan[f].kind == "logic" and plan[f].data[-1] is not None)
    x = Output(0, plan[f].cost, 12)
    tree = build(f, plan, x)
    demand(all(predict(tree, y) == f(y) for y in range(4096)))
    h, stats = learn(12, x.leaves, Fraction(1, 32), f)
    demand(not stats.unfinished)
    demand(all(predict(h, y) == f(y) for y in range(4096)))
    # Replace the positive selector by a two-input OR. Its one fiber
    # is not a subcube, even though the logical selector pins are.
    more = gate(selector, [threshold(1, [v[0], variable(1 << 12)])]+list(f.children[1:]))
    demand(active(more, 3, 2) is None)
    return dict(points=4096, predicted_cap=x.budget, observed=x.paid,
                calls=stats.calls, comparator=x.leaves, output=stats.leaves)


def bridge():
    # The residual at zero is AND of an OR block and a final input.
    # Both an interior OR and the top AND contain multiple extra siblings.
    v = [variable(1 << i) for i in range(9)]
    a, b, c = threshold(3, v[1:4]), threshold(1, v[4:6]), threshold(1, v[6:8])
    for w in monotone(4):
        if not essential(w, 4) or not essential(restrict(4, w, 0, 0), 3):
            continue
        base = gate(restrict(4, w, 0, 0), [a, b, c])
        if base.op() != "and" or not any(g.op() == "or" for g in base.children):
            continue
        parent = gate(w, [v[0], a, b, c])
        if parent.k or len(parent.children) != 4:
            continue
        target = threshold(2, [parent, v[8]])
        bare = threshold(2, [base, v[8]])
        log = Counter()
        h = insert(bare, 1, 0, target, 4, log)
        demand(truth(h, 9) == truth(target, 9) and log["bounded"])
        return dict(table=w, log=log, points=512)
    raise ValueError("no test gate")


def cap_regression():
    # The number of side charges cannot exceed the number of cheap blocks.
    v = [variable(1 << j) for j in range(30)]
    target = threshold(3, [threshold(6, v[i:i+6]) for i in range(0, 30, 6)])
    plan = prepare(target, 4)
    cost = plan[target].cost
    report = Output(0, cost, 3*(cost+1))
    t = build(target, plan, report)
    demand(cost == 5 and report.cutoff == 18 and report.leaves == 988)
    todo = [(t, 0, (1 << 30)-1)]
    unresolved = Fraction(0)
    while todo:
        node, lo, hi = todo.pop()
        if type(node) is bool:
            if target(lo) != target(hi):
                unresolved += Fraction(1, 1 << (30-(lo ^ hi).bit_count()))
            else:
                demand(target(lo) == node)
        else:
            bit, l, r = node
            b = 1 << bit
            demand((lo ^ hi) & b)
            todo.extend(((l, lo, hi ^ b), (r, lo | b, hi)))
    demand(unresolved == report.unfinished <= Fraction(1, 2))
    return dict(cost=cost, depth=report.cutoff, leaves=report.leaves,
                charged=report.paid, unresolved=str(unresolved))


if __name__ == "__main__":
    out = dict(checking=[exact_small(i) for i in range(5)], ranks=check_growth(),
               selectors=selector_cases(), grouping=bridge(), cap=cap_regression())
    print(json.dumps(out, indent=2, sort_keys=True))
