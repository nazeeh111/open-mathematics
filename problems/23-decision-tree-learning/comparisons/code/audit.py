"""Exhaust all increasing truth tables through five variables.

The verifier computes comparison width independently by antichains,
extracts extremal certificates from the full table, and audits every
answer of the learner's explicit tree. Truth tables and width are only
used here. The learner receives an integer n and a black-box callback.
"""
from collections import Counter
from dataclasses import asdict
from random import Random
import json
from compare import check, learner, predict, bits


def tables(n):
    if not n:
        yield 0
        yield 1
    else:
        smaller = tuple(tables(n-1))
        for lo in smaller:
            for hi in smaller:
                if not lo & ~hi:
                    yield lo | (hi << (1 << (n-1)))


def descriptors(n, ys):
    a = (1 << n)-1

    def extremal(x):
        pins = x if ys[x] else a ^ x
        return all(ys[x ^ b] != ys[x] for b in bits(pins))

    def conflict(i, j):
        bad = better = False
        for x in range(a+1):
            if x & (i | j):
                continue
            bad |= ys[x | i] < ys[x | j]
            better |= ys[x | j] < ys[x | i]
        return bad and better

    h = sum(map(extremal, range(a+1)))
    pairs = {i | j for i in bits(a) for j in bits(a) if i < j and conflict(i, j)}
    width = max(x.bit_count() for x in range(a+1)
                if all((i | j) in pairs for i in bits(x) for j in bits(x) if i < j))
    return h, width


def audit(n, f):
    m = 1 << n
    y = tuple(bool(f(x)) for x in range(m))
    h, width = descriptors(n, y)
    calls = []

    def ask(x):
        calls.append(x)
        return y[x]

    tree, log = learner(n, ask)
    check(log.calls == len(calls) and all(0 <= x < m for x in calls))
    check(log.minterms + log.maxterms <= h and log.width <= width)
    check(log.passes <= h+1 and log.splits <= log.passes*n*(h-1))
    check(h <= log.leaves <= log.peak_product <= h**width)
    if width <= 1:
        check(h == log.leaves)
    calls.clear()
    check(all(predict(tree, x) == b for x, b in enumerate(y)))
    check(not calls)
    count = 0
    stack = [(tree, 0)]
    while stack:
        t, pins = stack.pop()
        if type(t) is bool:
            count += 1
        else:
            i, u, v = t
            check(0 <= i < n and not (pins >> i & 1))
            stack.extend(((u, pins | (1 << i)), (v, pins | (1 << i))))
    check(count == log.leaves)
    return dict(h=h, w=width, **asdict(log))


def small(n):
    cases = points = total = 0
    hist = Counter()
    high = {}
    for table in tables(n):
        info = audit(n, lambda x: (table >> x) & 1)
        cases += 1
        points += 1 << n
        total += info["calls"]
        hist[info["w"]] += 1
        for name, v in info.items():
            high[name] = max(high.get(name, 0), v)
    check(cases == (2, 3, 6, 20, 168, 7581)[n])
    return dict(n=n, cases=cases, points=points, total=total, widths=dict(hist), maxima=high)


def random(rng):
    n = 8
    worst = queries = 0
    for _ in range(200):
        terms = [rng.randrange(1, 1 << n) for _ in range(rng.randrange(2, 17))]
        info = audit(n, lambda x: any(x & t == t for t in terms))
        queries += info["calls"]
        worst = max(worst, info["leaves"])
    return dict(cases=200, n=n, points=200 << n, queries=queries, worst_size=worst)


def scarce(n, order):
    # Threshold weights (2^(n-1),...,1), with a hidden permutation.
    # A sharp half-space of every depth with <= n+1 leaves.
    limit = sum(1 << i for i in range(0, n, 2))
    to_weight = tuple((1 << (n-1-j), 1 << i) for j, i in enumerate(order))

    def ask(x):
        return sum(w for w, b in to_weight if x & b) >= limit

    tree, log = learner(n, ask)
    check(log.width == 1 and log.leaves == n+1)
    seen = tests = 0
    stack = [(tree, 0, (1 << n)-1)]
    while stack:
        t, x, y = stack.pop()
        if type(t) is bool:
            check(ask(x) == t == ask(y))
            seen += 1
            tests += 1 << (x ^ y).bit_count()
        else:
            i, u, v = t
            b = 1 << i
            check((x ^ y) & b)
            stack.extend(((u, x, y ^ b), (v, x | b, y)))
    check(seen == n+1 and tests == 1 << n)
    return dict(n=n, covered=tests, **asdict(log))


if __name__ == "__main__":
    rng = Random(20261221)
    order = list(range(37))
    rng.shuffle(order)
    print(json.dumps(dict(exhaustive=[small(i) for i in range(6)],
                          random=random(rng), halfspace=scarce(len(order), order)),
                     indent=2, sort_keys=True))
