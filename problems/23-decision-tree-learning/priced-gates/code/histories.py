"""Compare grouped search with unrestricted prefix orders and raw truth tables."""
from collections import Counter
from dataclasses import replace
from itertools import combinations, product
import json

from budget import Plan, bits, demand, prices
from census import costs, output_rank, tables
from learner import expand
from orbits import classes, grids, resolve
from prices import as_list, optimize
from traces import domain, primes, subfamilies, witnessed
from trees import predict, summary


def first(parts):
    return tuple(p.area & -p.area for p in parts)


def lists_for(parts, truth):
    reps = first(parts)
    def code(x):
        return sum(i for j, i in enumerate(reps) if x >> j & 1)
    return tuple(tuple(code(x) for x in side)
                 for side in primes((1 << len(parts))-1, truth))


def compare(parts, truth, budget, counts, raw=False):
    """A formal costly call is a literal program with independently priced fee.

    Evaluate the actual tree and check its fee. The second search may take
    any raw prefix probe and any heavy request with the very same path cost.
    """
    rows = lists_for(parts, truth)
    groups, missing = classes(rows, parts)
    demand(missing is None, "truth table left a gap")
    weight = {i: w for c, w in prices(parts, groups) for i in bits(c)}
    ungrouped = tuple(replace(p, floor=weight[i]+1) for p, i in zip(parts, first(parts)))
    q, r = Counter(), Counter()
    n = sum(p.area.bit_count() for p in parts)
    opt = optimize(rows, parts, budget, n, q, groups)
    ref = optimize(rows, ungrouped, budget, n, r)
    counts["trials"] += 1
    counts["pruned"] += q["plan_cuts"] > 0
    counts["grouped"] += q["plan_states"]
    counts["baseline"] += r["plan_states"]
    counts["heterogeneous"] += any(p.charge != weight[i] for p, i in zip(parts, first(parts)))
    if opt is None or ref is None:
        demand(opt is None and ref is None, "feasibility disagreement")
        counts["infeasible"] += 1
        return
    demand(opt[0] == ref[0], "budgeted normalization changed optimum")
    counts["feasible"] += 1
    tree, loss = expand(Plan(sum(p.area for p in parts), opt[1], (), opt[0], 1), n)
    summary(tree)
    demand(not loss and output_rank(tree) <= opt[0], "rank or horizon")
    if raw:
        values = 0
        for x in range(1 << n):
            y = sum(predict(p.program, x) << i for i, p in enumerate(parts))
            expected = truth >> y & 1
            demand(predict(tree, x) == expected, "mixed child answer")
            values |= expected << x
            counts["words"] += 1
        if all(p.chain for p in parts):
            demand(costs(n, values)[1] == opt[0], "changed arbitrary-bit optimum")
            counts["raw_optima"] += 1


def build(spec):
    at, out = 0, []
    for code in spec:
        if isinstance(code, tuple):
            charge, fee = code
            bit = 1 << at
            out.append(Plan(bit, as_list(bit, ((bit, 1),)).program, (), fee, charge+1))
            at += 1
        else:
            order = tuple((1 << (at+j), int(c)) for j, c in enumerate(code))
            out.append(as_list(sum(i for i, _ in order), order))
            at += len(code)
    return tuple(out)


def budget_trials():
    counts = Counter()
    specs = (
        ("1", "11", "00", "010"),
        ((2, 4), (3, 3), (1, 2), "0"),
        ((3, 3), "11", "10", "1"),
        ("101", "1", (1, 3), (3, 4)),
        ("00", "0101", "01011", "001010"),
    )
    for n in (3, 4):
        mask = (1 << n)-1
        for t in tables(n):
            if domain(primes(mask, t)) != mask:
                continue
            for j, spec in enumerate(specs):
                parts = build(spec[:n])
                for cap in range(1 + sum(p.charge for p in parts)):
                    compare(parts, t, cap, counts, raw=(j < 4 and n == 3))
    demand(all(counts[k] for k in ("raw_optima", "infeasible", "heterogeneous", "pruned")),
           "controls never fired")
    return dict(counts)


def swaps():
    parts = build(("1",)*4)
    counts = Counter()
    for t in tables(4):
        rows = primes(15, t)
        if domain(rows) != 15:
            continue
        autos = []
        for i, j in combinations(first(parts), 2):
            if all((t >> x & 1) == (t >> (x ^ i ^ j) & 1)
                   for x in range(16) if x & i and not x & j):
                autos.append(i | j)
        for a, b in product(*map(subfamilies, rows)):
            if not witnessed(a, b) or not witnessed(b, a):
                continue
            partial = a, b
            open_points = {x for x in range(16) if all(x & r for r in a)
                           and all(r & ~x for r in b)}
            log = Counter()
            groups, gap = resolve(partial, parts, 0, log)
            counts["comparisons"] += 1
            counts["orbit_gaps"] += log["orbit_gaps"]
            counts["grid_gaps"] += log["grid_gaps"]
            if gap is not None:
                demand(gap in open_points, "inconsistent gap")
            else:
                demand(not open_points, "missed gap")
            during, obstruction = classes(partial, parts)
            if obstruction is None:
                demand(all(any(not m & ~c for c in during) for m in autos),
                       "symmetry of a true section was split")
                counts["passed_screen"] += 1
                counts["true_pairs"] += len(autos)
    return dict(counts)


def charge_test():
    # With one symmetric class a majority-of-three can require all
    # three inputs. Each request costs one even when their individual
    # charges are 2, 3 and 1. The worst path pays the full fee sum.
    from budget import separator
    parts = build(((2, 4), (3, 3), (1, 2)))
    rows = ((3, 5, 6),)*2
    group = (7,)
    records = []
    for cap in (2, 3):
        log = Counter()
        rule = separator(rows, parts, cap, log, group)
        plan = optimize(rows, parts, cap, 3, log, group)
        if cap == 2:
            demand(rule is None and plan is None, "charged only once for a class")
        else:
            demand(rule is not None and plan is not None and plan[0] == 9,
                   "wrong minimum charge or continuation fee")
            physical, loss = expand(Plan(7, plan[1], (), 9, 1), 3)
            demand(not loss, "partial majority")
            for x in range(8):
                answer = int(x.bit_count() >= 2)
                demand(predict(rule, x) == answer and predict(physical, x) == answer,
                       "charged majority returned wrong label")
        records.append(dict(cap=cap, fee=plan[0] if plan else None, **log))
    return records


def survived_screen():
    # Edges of the nine-cycle. Omit the negative prime complementary
    # to every third vertex. Its maximal independent set has no
    # one-for-one exchange to another maximal independent set.
    from sandwich import hierarchy
    order = (1, 8, 16, 2, 32, 64, 4, 128, 256)
    edges = tuple(order[i-1] | v for i, v in enumerate(order))
    t = sum(1 << x for x in range(512) if any(x & p == p for p in edges))
    negative, positive = primes(511, t)
    partial = tuple(v for v in negative if v != 504), positive
    demand(witnessed(*partial) and witnessed(*partial[::-1]), "lost witness")
    demand(len(hierarchy(partial, 511)) == 10, "merged cycle vertices")
    holes = [x for x in range(512) if all(q & x for q in partial[0]) and
             not any(p & x == p for p in partial[1])]
    demand(holes == [7], "cycle hole")
    records = []
    for spec in (("1",)*9, ((1, 2),)*4 + ("1",)*5):
        parts = build(spec)
        st = Counter()
        groups, point = resolve(partial, parts, 4, st)
        demand(groups is None and point == 7 and not st["orbit_gaps"]
               and st["grid_gaps"] == 1, "wrong fallback")
        if spec[0] != "1":
            demand(st["separator_states"] > 1, "mixed slice never branched")
        records.append(dict(st))
    return dict(holes=holes, negative=partial[0], runs=records)


def grid_test():
    # The cyclic example in the count-grid lemma forces three interiors.
    # With m=4, the smallest allowed product is exactly 4*4^2.
    stats = Counter()
    free = (15, 240, 3840)
    def covered(x):
        return any(not c & ~x and x & free[j-1] for j, c in enumerate(free))
    for bound in (63, 64):
        entries = set()
        for low, high in grids(free, bound):
            demand(low | high == 4095 and not low & high, "grid pins")
            x = tuple((high & c).bit_count() for c in free)
            demand(x not in entries, "repeated vector")
            entries.add(x)
            if not covered(low) and not covered(high):
                stats["gaps_"+str(bound)] += 1
        stats["counts_"+str(bound)] = len(entries)
    demand(stats["gaps_63"] == 0 and stats["gaps_64"] == 27 and stats["counts_64"] == 125,
           "interior bound check")
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(dict(grid=grid_test(), masks=swaps(), plans=budget_trials(),
                          cycle=survived_screen(), prices=charge_test()),
                     indent=2, sort_keys=True))
