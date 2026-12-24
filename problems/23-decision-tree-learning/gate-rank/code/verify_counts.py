"""Checks for partially symmetric gates, including compressed expansions."""
from fractions import Fraction
from itertools import product
from json import dumps
from math import comb

from compiler import Plan, learn
from counts import CountTable
from modules import Op, evaluate, normalize, primes
from trees import demand, leaves, predict, summary
from verify_ranks import cost


def emit(**data):
    print(dumps(data, sort_keys=True), flush=True)


def gate(children, *limits):
    children = tuple(children)
    k = len(limits).bit_length()-1
    return Op(children, CountTable(limits, len(children)-k))


def cardinality(n, lower):
    # A sequential scan stops on the lower-th one, or after n-lower+1 zeros.
    return comb(n, lower) + comb(n, lower-1)


def direct_mixed():
    out = []
    for m in (1, 2, 3, 4):
        n = 9+m
        # A hidden named bit, two OR lists of varying lengths,
        # a two-term mixed list and a non-list majority.
        pool = [1 << i for i in range(n)]
        i = pool.pop()
        line1 = gate(pool[:m], 1)
        line2 = gate(pool[m:m+2], 1)
        mixed = gate((pool[m+2], gate(pool[m+3:m+5], 2)), 1)
        majority = gate(pool[m+5:m+8], 2)
        root = gate([i, line1, line2, mixed, majority], 3, 2)
        root = normalize(root, n)
        plan = Plan(root, n, n)
        tree = plan.write()
        values = tuple(evaluate(root, x) for x in range(1 << n))
        demand(all(predict(tree, x) == y for x, y in enumerate(values)), 'mixed semantics')
        r = cost(values, 0, 0)
        demand(r <= plan.rank <= 7*r, 'mixed rank')
        cap = 4
        short = Plan(root, n, cap).write()
        for fixed, ones, y in leaves(short):
            if fixed.bit_count() < cap:
                demand(evaluate(root, ones) == y == evaluate(root, ones | (((1 << n)-1) ^ fixed)),
                       'premature leaf')
        out.append(dict(n=n, full=summary(tree), short=summary(short), rank=plan.rank,
                        optimum=r, states=len(plan.cache)))
    emit(case='mixed', results=out)


def grouping():
    # Check the rank claimed for each type, including unequal-list repeats,
    # against exhaustive first-raw-query search on the uncompressed function.
    n = 9
    pool = [1 << i for i in range(n)]
    trials = 0
    for t, u in product((1, 2), (1, 3)):
        left = gate(pool[:2], t)
        right = gate(pool[2:5], u)
        for threshold in (2, 3, 4):
            root = normalize(gate([left, right, *pool[5:]], threshold), n)
            plan = Plan(root, n, n)
            table = tuple(evaluate(root, x) for x in range(1 << n))
            for a, b in [(0, 0), (1, 0), (0, 1), (1, 4), (4, 1), (3, 3)]:
                want = cost(table, a, b)
                got = plan.fill(plan.initial(plan.root, a, b))
                demand(want == got, 'grouping versus unrestricted optimization')
                trials += 1
    emit(case='unequal_lengths', n=n, reward_comparisons=trials)


def large(n, threshold):
    root = gate((1 << i for i in range(n)), threshold)
    size = cardinality(n, threshold)
    plan = Plan(root, n, n)
    tree = plan.write()
    count, depth = summary(tree)
    demand((count, depth) == (size, n), 'threshold count')
    for fixed, ones, y in leaves(tree):
        demand((ones.bit_count() >= threshold) == y ==
               ((ones.bit_count()+n-fixed.bit_count()) >= threshold), 'threshold leaf')
    demand(len(primes(root, 1, 3)) == 3, 'prime cap')
    emit(case='large_direct', n=n, threshold=threshold, size=size, states=len(plan.cache),
         rank=plan.rank, expanded=count)


def hidden(n, kind):
    data = (1 << (n-1))-1
    calls = 0
    if kind == 'ramp':
        s, a = 2*n, 1
        def f(x):
            return x & data == data or bool(x >> (n-1) and x & data)
    else:
        s, a = cardinality(n, 2), 0
        def f(x):
            return x.bit_count() >= 2

    def ask(x):
        nonlocal calls
        calls += 1
        return f(x)

    stats = {}
    tree = learn(n, s, Fraction(1, 4), ask, stats=stats, counts=True)
    demand(stats['budget'] <= a, 'hidden parameter')
    for fixed, ones, y in leaves(tree):
        demand(f(ones) == y == f(ones | (((1 << n)-1) ^ fixed)), 'hidden leaf')
    emit(case=kind, n=n, queries=calls, upper=s, tree=summary(tree), stats=stats)


if __name__ == '__main__':
    grouping()
    direct_mixed()
    large(64, 2)
    large(72, 71)
    hidden(16, 'threshold')
    hidden(15, 'ramp')
