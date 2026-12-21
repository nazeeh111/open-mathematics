"""Independent brute-force order optima and exact membership synthesis."""
from collections import Counter
from itertools import permutations
import json

from audit import tables
from compare import bits, check, predict
from defects import ordered, peel
from ending import learner, verify_lower


def choices(n, truth):
    """Tabulate costs directly from full truth tables. No use of search routines."""
    mask = (1 << n)-1
    signed = [[(truth[x if b else mask ^ x] == b) for x in range(mask+1)]
              for b in (False, True)]
    terms = [(b, x) for b, yz in enumerate(signed) for x in range(mask+1)
             if yz[x] and all(not yz[x ^ i] for i in bits(x))]
    values = {}
    for x in range(1, mask+1):
        for j in bits(x):
            missing = [0, 0]
            pivot = [0, 0]
            for b, yz in enumerate(signed):
                for y in range(1 << n):
                    if y & ~x or not y & j:
                        continue
                    pivot[b] += yz[y] and not yz[y ^ j]
            for b, c in terms:
                if c & ~x or not c & j:
                    continue
                bad = sum(not signed[b][(c ^ j) | i] for i in bits(x ^ c))
                missing[b] = max(missing[b], bad)
            values[x, j] = (*pivot, sum(pivot), *missing, max(missing))

    def costs(order):
        seen = 0
        best = (0,)*6
        for j in order:
            seen |= j
            best = tuple(map(max, best, values[seen, j]))
        return best

    opt = [0]*(6 if not n else 0)
    for order in permutations(bits(mask)):
        score = costs(order)
        opt = list(map(min, opt, score)) if opt else score
    return terms, opt, costs, signed


def count(tree):
    total = 0
    todo = [tree]
    while todo:
        t = todo.pop()
        if type(t) is bool:
            total += 1
        else:
            todo.extend(t[1:])
    return total


def case(n):
    mask = (1 << n)-1
    hist = Counter()
    for table in tables(n):
        truth = [bool((table >> x) & 1) for x in range(1 << n)]
        terms, opt, costs, signed = choices(n, truth)
        for j, rule in enumerate(((False,), (True,), (False, True))):
            target = truth.__getitem__
            tree, order, cap, why, log = learner(n, target, rule)
            check(cap == opt[j] == costs(order)[j])
            verify_lower(n, target, cap, why, rule)
            hist["calls"] += log["calls"]
            hist["solved"] += 1
            hist["max_peak"] = max(hist["max_peak"], cap)
            check(all(predict(tree, x) == truth[x] for x in range(mask+1)))
            check(count(tree) <= max(1, n*cap if j == 2 else 1 + n*n*cap))
            ks = [(b, c) for b, c in terms if b in rule]
            info = [(c, i, sum(bit for bit in bits(mask ^ c)
                               if not signed[b][(c ^ i) | bit]))
                    for b, c in ks for i in bits(c)]
            pi, budget = peel(mask, info)
            check(budget == opt[3+j] == costs(pi)[3+j])
            alt, stats = ordered(n, target, rule)
            check(all(predict(alt, x) == truth[x] for x in range(mask+1)))
            bound = (1 << budget)*len(ks)
            check(count(alt) <= max(1, bound if j == 2 else 1+n*bound))
            check(stats["defect"] <= budget and stats["passes"] <= len(ks)+1)
            hist["defect_calls"] += stats["calls"]
            hist["max_defect"] = max(hist["max_defect"], budget)
    return dict(n=n, **hist)


def priority(n):
    # The highest-order inspected bit uses a scrambled physical index.
    # The final coordinate has two choices. Earlier exits alternate.
    def target(x):
        for i in range(n):
            b = bool(x & (1 << ((11*i+1) % n)))
            if b == (i % 2 == 0) or i == n-1:
                return b
        raise ValueError("empty")

    t, _, cap, why, stats = learner(n, target)
    check(count(t) == n+1 and cap == 2)
    verify_lower(n, target, cap, why)
    prefix = 0
    for i in range(n):
        variable = (11*i+1) % n
        if i % 2:
            test = prefix
            prefix |= 1 << variable
        else:
            test = prefix | (1 << variable)
        check(predict(t, test) == target(test))
    # Prove agreement on every input using endpoint sufficiency.
    stack = [(t, 0, (1 << n)-1)]
    covered = 0
    while stack:
        node, lo, hi = stack.pop()
        if type(node) is bool:
            check(target(lo) == node == target(hi))
            covered += 1 << (hi ^ lo).bit_count()
            continue
        i, l, r = node
        v = 1 << i
        check(v & (lo ^ hi))
        stack.extend(((l, lo, hi ^ v), (r, lo | v, hi)))
    check(covered == 1 << n)
    return dict(n=n, peak=cap, leaves=count(t), checked=covered, **stats)


if __name__ == "__main__":
    print(json.dumps(dict(cases=[case(i) for i in range(5)], priority=priority(23)),
                     indent=2, sort_keys=True))
