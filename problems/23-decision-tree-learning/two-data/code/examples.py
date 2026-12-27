"""Run hidden selectors and nested examples with the ordinary output interface."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb

from learner import (learn, demand, write, submasks, plan, recover,
                     ceil_log, chain_partition, hierarchy, quotient,
                     inside, controlled)
from trees import leaves, predict, summary


def test(n, size, fn, eps=Fraction(1, 64)):
    calls = set()

    def oracle(x):
        demand(0 <= x < 1 << n and x not in calls, 'unexpected query')
        calls.add(x)
        return int(fn(x))

    tree, info = learn(n, size, eps, oracle)
    demand(info['queries'] == len(calls), 'query count')
    count, depth = summary(tree)
    demand(count == info['leaves'] and depth == info['depth'], 'tree report')
    errors = sum(predict(tree, x) != fn(x) for x in range(1 << n))
    demand(Fraction(errors, 1 << n) <= eps, 'uniform error')
    demand(errors == 0, 'unexpected truncation in full-depth case')
    return dict(n=n, size=size, errors=errors, tolerance=str(eps), **info)


def selector(u, data, disj=False):
    c = (1 << (2*u))-1
    d = tuple(1 << i for i in range(2*u, 2*u+data))
    addresses = [z for z in submasks(c) if z.bit_count() == u]
    pairs = list(combinations(d, 2))
    demand(len(pairs) <= len(addresses) == comb(2*u, u), 'addresses')
    table = {}
    for r, z in enumerate(addresses):
        if r < len(pairs):
            i,j = pairs[r]
            table[z] = i | j, bool(disj and r % 2)
        else:
            table[z] = d[r % len(d)], False

    def oracle(x):
        a = x & c
        if a not in table:
            return int(a.bit_count() > u)
        mask, easy = table[a]
        return int(bool(x & mask) if easy else (x & mask) == mask)
    return oracle


def group(vals):
    return sum(1 << i for i, v in enumerate(vals) if v)


def majority(word):
    return int((word & 7).bit_count() >= 2)


def raw(u, d, switch):
    # All controls read first. Each middle address has a tree of 2 or 3 leaves.
    n = 2*u+d
    out = test(n, (1 << (2*u)) + comb(2*u, u) + comb(d, 2), selector(u, d, switch))
    demand(out['control_root'] and out['control_only'] and out['clashes'], 'missing structural search')
    return out


def expanded():
    # Replace one control and two data inputs by three-bit majorities.
    # A decision tree for majority has three leaves of either sign.
    outer = selector(2, 4, True)

    def oracle(x):
        return outer(group((majority(x), x&8, x&16, x&32,
                            majority(x >> 6), majority(x >> 9),
                            x&4096, x&8192)))

    size = 3**3 * (16 + 6 + 6)
    out = test(14, size, oracle)
    # Force the comparison at the true control cost, independently of
    # whether the learner stopped earlier with a cheaper plan.
    stats = Counter()
    pair = recover(14, size, oracle, stats)
    area = (1 << 14)-1
    blocks = hierarchy(pair, area)
    parts, pure = blocks[area]
    demand(len(parts) == 8 and not pure, 'wrong canonical children')
    pieces = chain_partition(pair, blocks)
    costs = {p & -p: len(pieces[p]) for p in parts}
    logical = quotient(pair, parts)
    children = {p: plan(inside(pair,p), p, 14, 9*18*ceil_log(size), Counter())
                for p in parts}
    log = Counter()
    result = controlled(pair, area, logical, parts, pieces, children, 6, 14, log)
    demand(result is not None, 'missing true trial')
    h = write(result, area, 14, log)
    demand(all(predict(h, x) == oracle(x) for x in range(1 << 14)), 'comparison tree')
    demand(log['refinements'] and out['refinements'], 'missing chain expansion')
    out['true_trial'] = dict(fee=result.fee, weight=sorted(costs.values()), **log)
    return out


def retries():
    # Distinguish the choice made in a discarded trial from the one at
    # the root of the returned plan. Three majority blocks feed majority.
    def oracle(x):
        return int(sum(majority(x >> shift) for shift in (0, 3, 6)) >= 2)
    out = test(9, 126, oracle)
    demand(out['control_wins'] == 3 and out['planning_budget'] == 2 and
           not out['accepted_wins'] and not out['control_root'], 'trial accounting')
    return out


def repeated():
    # Nested majority profiles with successively larger data blocks.
    # The first test for the explicit size bound is always the fresh bit.
    def apply(x, k):
        a = (x & 1) == 1
        b = x & 2 != 0
        if k == 0:
            return majority(x)
        if a == b:
            return int(a)
        return apply(x >> 2, k-1)
    return test(15, (6+2)*(1 << 6)-2, lambda x: apply(x, 6))


def truncated():
    # A disjunction of two conjunctions. Check leaf mass at the real cutoff
    # by counting extensions of a leaf on which both terms still fail.
    m, n = 13, 26
    first = (1 << m)-1
    second = first << m

    def oracle(x):
        return int(x & first == first or x & second == second)

    eps = Fraction(1,4)
    size = m*(m+1)+1
    h, info = learn(n, size, eps, oracle)
    errors = 0
    for known, high, b in leaves(h):
        zero = 1
        for row in (first, second):
            zero *= (1 << (row & ~known).bit_count()) - int(not (known ^ high) & row)
        errors += zero if b else (1 << (n-known.bit_count()))-zero
    demand(0 < errors <= eps*(1 << n) and info['cutoffs'], 'no actual truncation')
    return dict(n=n, errors=errors, tolerance=str(eps), size=size, **info)


if __name__ == '__main__':
    data = [('and', raw(2, 4, False)), ('mixed', raw(2, 4, True)),
            ('larger', raw(3, 5, True)), ('blocks', expanded()),
            ('nested', repeated()), ('discarded', retries()), ('truncated', truncated())]
    print(json.dumps(dict(data), indent=2, sort_keys=True))
