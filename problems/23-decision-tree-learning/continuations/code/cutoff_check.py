"""Positive control for the depth cutoff and a counterexample to a metric."""
from fractions import Fraction
import json

from learn import learn
from trees import Node, demand, predict


def check():
    t, report = learn(3, 6, Fraction(1, 16), lambda x: int(x.bit_count() > 1))
    demand(all(predict(t, x) == int(x.bit_count() > 1) for x in range(8)),
           'majority labels')
    demand(report['new_root'] and report.get('extras', 0) == 0, 'wrong comparison')
    result = dict(majority=dict(new_root=report['new_root'], extras=report['extras']))
    n, seen = 16, set()

    def target(x):
        return int((x & 7).bit_count() >= 2 or (x >> 3) == 8191)

    def query(x):
        demand(0 <= x < 1 << n and x not in seen, 'unexpected query')
        seen.add(x)
        return target(x)

    # Evaluate the majority first. Attach an AND with 14 leaves
    # to each of its three negative exits, retaining three positives.
    epsilon = Fraction(1, 2)
    tree, log = learn(n, 3+3*14, epsilon, query)
    cutoff = log['cutoff']
    misses = 0
    intervals = set()
    for x in range(1 << n):
        a = tree
        fixed = 0
        while isinstance(a, Node):
            demand(not fixed & a.bit, 'repeat')
            fixed |= a.bit
            a = a.high if a.bit & x else a.low
        if a != target(x):
            demand(a == 0 and fixed.bit_count() == cutoff, 'error above cutoff')
            intervals.add((fixed, x & fixed))
            misses += 1
    mass = Fraction(len(intervals), 1 << cutoff)
    demand(log['queries'] == len(seen), 'query count')
    demand(cutoff < n and log['cutoffs'] == len(intervals), 'missing cutoff')
    demand(0 < Fraction(misses, 1 << n) <= mass <= epsilon, 'mass estimate')
    result['shortened'] = dict(queries=len(seen), fee=log['fee'], leaves=log['leaves'],
                               depth=log['depth'], cutoff=cutoff, cut_leaves=len(intervals),
                               unresolved=str(mass), wrong=misses, words=1 << n)
    return result


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
