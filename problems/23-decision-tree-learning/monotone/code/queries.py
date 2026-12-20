"""Deterministic coverage of small hidden read-once formulas and unseen inputs."""
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from random import Random
import json
from gates import require
from learner import (Interpolate, collapse, construct, cutoff, ordered, predict, proper,
                     run, support, value)


@lru_cache(None)
def shapes(n):
    if n == 1:
        return ((0,),)

    def children(left, smallest=1, last=None):
        if not left:
            yield ()
            return
        for k in range(smallest, min(left, n-1)+1):
            for child in shapes(k):
                if k == smallest and last is not None and child < last:
                    continue
                for rest in children(left-k, k, child):
                    yield (child,) + rest

    # Include nested AND gates inside AND and ORs inside OR as input.
    return tuple((k, group) for group in children(n) for k in range(1, len(group)+1))


def label(shape, it):
    if len(shape) == 1:
        return next(it)
    k, g = shape
    return k, tuple(label(h, it) for h in g)


def exact_size(table, n):
    # Independent dynamic program over partial assignments for every possible split.
    @lru_cache(None)
    def visit(bits, x):
        if not bits:
            return 1, table[x]
        ans = 1 << n
        for i in range(n):
            b = 1 << i
            if not (bits & b):
                continue
            l, a = visit(bits ^ b, x)
            r, c = visit(bits ^ b, x | b)
            if a is not None and a == c:
                return 1, a
            ans = min(ans, l+r)
        return ans, None
    return visit((1 << n)-1, 0)[0]


def rank(t):
    if type(t) is bool:
        return 0
    l, r = rank(t[1]), rank(t[2])
    return max(l, r)+int(l == r)


def check(n, rng):
    cases = points = charge = max_queries = all_queries = inflation = depth = 0
    eps = F(1, 8)
    ratio = F(1)
    shapeset = shapes(n)
    for shape in shapeset:
        order = list(range(n))
        rng.shuffle(order)
        target = label(shape, iter(order))
        table = tuple(value(target, x) for x in range(1 << n))
        s = exact_size(table, n)
        queries = []

        def ask(x):
            queries.append(x)
            return table[x]

        output, report, calls = proper(n, s, eps, ask)
        require(calls == len(queries) and report.cut_mass <= eps)
        queries.clear()
        require(all(predict(output, i) == z for i, z in enumerate(table)))
        require(not queries)
        max_queries = max(max_queries, calls)
        all_queries += calls
        charge = max(charge, report.max_charges)
        require(rank(output) <= report.max_charges <= 1+10*(s-1).bit_length())
        depth = max(depth, report.depth)
        ratio = max(ratio, F(report.leaves, s))
        inflation += int(report.leaves > s)
        points += len(table)
        cases += 1
    return dict(n=n, formulas=cases, points=points, queries=all_queries,
                max_queries=max_queries, charges=charge, max_depth=depth,
                larger_than_optimal=inflation, max_inflation=str(ratio))


def example():
    # One useful threshold tree plus 32 irrelevant variables.
    target = (2, ((1, (1, 7)), (3, (11, 13, 17, 19, 23)), (1, (31, 40))))
    n = 41
    truth = lambda x: value(target, x)
    inv = Interpolate(n, truth)
    candidate = ordered(collapse(inv.learn()))
    require(support(candidate) == support(target))
    full, report = construct(candidate, cutoff(1 << 9, F(1, 32)))
    indicators = []
    width = support(candidate)
    coords = [i for i in range(n) if width >> i & 1]
    for cap in range(1, len(coords)+1):
        tree, stats = construct(candidate, cap)
        failures = repairs = long = 0
        for row in range(1 << len(coords)):
            x = sum(((row >> j) & 1) << bit for j, bit in enumerate(coords))
            y = truth(x)
            val, d, u = run(candidate, x)
            require(val == y == predict(full, x) and u <= report.max_charges)
            failures += predict(tree, x) != y
            repairs += d > cap
            long += d >= cap
        require(stats.cut_mass == F(repairs, 512))
        require(failures <= repairs)
        tail = sum(comb(cap, j) for j in range(report.max_charges+1))
        require(long * 2**cap <= 512 * tail)
        indicators.append([cap, stats.leaves, failures, repairs])
    return dict(variables=n, queries=inv.calls, nodes=inv.nodes,
                accurate_leaves=report.leaves, charges=report.max_charges,
                columns=["cut", "leaves", "mistakes", "unfinished"], data=indicators)


def smoke():
    for b in (True, False):
        h, report, q = proper(12, 1, F(1, 4), lambda x: b)
        require(h is b and q <= 2 and report.leaves == 1)


if __name__ == "__main__":
    rng = Random(20261220)
    smoke()
    print(json.dumps(dict(small=[check(i, rng) for i in range(1, 7)],
                          ignored=example()), indent=2, sort_keys=True))
