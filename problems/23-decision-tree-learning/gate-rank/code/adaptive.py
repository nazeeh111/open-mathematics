"""One oracle entry point with no structural parameter as input.

The output leaf bound is polynomial for all promised targets. The worst
case total time bound is quasipolynomial. See ../README.md for the
parameter ranges in which the total time guarantee is polynomial.
"""
from fractions import Fraction
from functools import cache
from math import isqrt

import combined
import rank_lifts
import separated
from trees import ceil_log, demand, summary


def learn(n, size, epsilon, ask, *, stats=None):
    """Try verified structural bounds in increasing order of their exponents."""
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, 'invalid problem parameters')
    eps = Fraction(epsilon)
    query = cache(ask)
    calls = 0
    cap = ceil_log(size)
    max_depth = 4*cap + 3*(17*cap+ceil_log(1/eps))

    def accepted(tree, name, total, **details):
        if stats is not None:
            count, depth = summary(tree)
            stats.update(method=name, exponent=total, attempts=calls,
                         queries=query.cache_info().misses, leaves=count, depth=depth, **details)
            if name == 'lifts':
                demand(count <= size*(1 << details['bottom']), 'rank expansion')
            else:
                demand(depth <= min(n, max_depth), 'restart expansion')
        return tree

    if query(0) == query((1 << n)-1):
        return accepted(int(query(0)), 'constant', 0)
    demand(size > 1, 'nonconstant oracle with a one-leaf promise')
    end = min(n-1, ceil_log(size+1)**2)
    for t in range(end+1):
        # A zero-restart separated trial includes ordinary gate success.
        for budget in range(min(cap, t)+1):
            h = t+1-budget
            if h > n:
                continue
            for method in ((separated,) if not budget else (combined, separated)):
                calls += 1
                tree = method.trial(n, size, eps, query, h, budget)
                if tree is not None:
                    return accepted(tree, method.__name__, t, classes=h, restarts=budget)
        k = isqrt(t)
        if k*k == t:
            a = min(size, (1 << k)-1)
            calls += 1
            report = {}
            tree = rank_lifts.learn(n, size, eps, query, exceptions=a, stats=report)
            if tree is not None:
                return accepted(tree, 'lifts', t, exceptions=a, bottom=report['bottom'])
    raise ValueError('no successful trial under the target promise')
