"""Independent optimization and an exhaustive census through five variables."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json

from budget import Node, bits, demand, join
from learner import discover, expand
from trees import leaves, predict, summary


def tables(n):
    out = (0, 1)
    for j in range(n):
        out = tuple(a | (b << (1 << j)) for a in out for b in out if not a & ~b)
    return out


@cache
def costs(n, t):
    """Four simultaneous recurrences, each minimizing independently."""
    if not t:
        return 1, 0, 1, 0
    if t == (1 << (1 << n))-1:
        return 1, 0, 0, 1
    values = []
    for j in range(n):
        i = 1 << j
        lo = hi = 0
        for a in range(1 << (n-1)):
            u = (a % i) + 2*i*(a//i)
            lo |= ((t >> u) & 1) << a
            hi |= ((t >> (u+i)) & 1) << a
        if lo == hi:
            return costs(n-1, lo)
        x, y = costs(n-1, lo), costs(n-1, hi)
        values.append((x[0]+y[0], *(join(x[k], y[k]) for k in range(1, 4))))
    return tuple(map(min, zip(*values)))


def output_rank(t):
    if not isinstance(t, Node):
        return 0
    a, b = output_rank(t.low), output_rank(t.high)
    return a+1 if a == b else max(a, b)


def checker(counts):
    def check(plan, rows, parts, logical, complete):
        coords = tuple(bits(plan.area))
        n = len(coords)
        word = [sum(coords[i] for i in range(n) if x >> i & 1) for x in range(1 << n)]
        f = [int(any((p & x) == p for p in rows[1])) for x in word]
        demand(all(f[j] == int(all(q & x for q in rows[0])) for j, x in enumerate(word)),
               "hidden gap in claimed total child")
        t = sum(b << j for j, b in enumerate(f))
        _, opt, u, v = costs(n, t)
        h, missing = expand(plan, n)
        demand(not missing and all(predict(h, x) == y for x, y in zip(word, f)),
               "child failed")
        size, _ = summary(h)
        rank = output_rank(h)
        bound = 1 if opt == 1 else 7*(opt-1)-5+u+v-2*opt
        demand(1 <= plan.floor <= opt <= rank <= plan.fee <= bound, "rank bounds")
        demand(bool(plan.chain) == (opt == 1), "list classification")
        if opt >= 2:
            demand(plan.fee <= 7*plan.charge-3, "local proxy bound")
        counts["nodes"] += 1
        counts["complete_nodes"] += int(complete)
        counts["physical_tests"] += size-1
        counts["logical_slots"] += len(parts)
        counts["child_evaluations"] += len(word)
        counts["loose_floors"] += int(plan.floor < opt)
        counts["fee_above_rank"] += int(plan.fee > rank)
    return check


def trial(n, t, counts):
    lower, r, _, _ = costs(n, t)
    counts["targets"] += 1
    used = set()

    def ask(x):
        demand(x not in used and 0 <= x < 1 << n, "membership cache")
        used.add(x)
        return (t >> x) & 1

    log = Counter()
    plan, rows = discover(n, lower, ask, n, log, checker(counts))
    demand(len(used) == log["queries"], "query count")
    h, missing = expand(plan, n)
    size, depth = summary(h)
    demand(not missing and size >= lower and output_rank(h) >= r, "optimum bound")
    truth = 0
    for j in range(1 << n):
        truth |= predict(h, j) << j
        counts["words"] += 1
    demand(t == truth, "target mismatch")
    if rows is not None:
        pos, neg = set(), set()
        for j in range(1 << n):
            if (t >> j) & 1:
                if all(not ((t >> (j ^ i)) & 1) for i in bits(j)):
                    pos.add(j)
            elif all((t >> (j | i)) & 1 for i in bits(((1 << n)-1) ^ j)):
                neg.add(((1 << n)-1) ^ j)
        demand((set(rows[0]), set(rows[1])) == (neg, pos), "incomplete lists")
    counts["larger"] += int(size > lower)
    for key in ("queries", "corner_checks", "gaps", "internal_gaps", "rounds",
                "separator_states", "plan_states", "orbit_gaps", "grid_gaps",
                "symmetric_nodes", "merged_slots", "slices"):
        counts[key] += log[key]
    for i in range(depth+1):
        short, unresolved = expand(plan, i)
        loss = sum(Fraction(1, 1 << seen.bit_count()) * int(not value)
                   for seen, _, value in leaves(short) if seen.bit_count() == i)
        demand(unresolved <= loss, "incorrect early stop label")
        actual = sum(predict(short, x) != (t >> x & 1) for x in range(1 << n))
        demand(actual <= (1 << n)*unresolved, "cutoff underestimated error")
        counts["prefixes"] += 1


def check():
    report = []
    for n, total in enumerate((2, 3, 6, 20, 168, 7581)):
        data = Counter(n=n)
        for t in tables(n):
            trial(n, t, data)
        demand(data["targets"] == total, "monotone census")
        report.append(dict(data))
    return report


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
