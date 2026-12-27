"""All increasing functions through five bits with only the optimal leaf budget."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json

from learner import learn, scale
from trees import demand, leaves, predict


@cache
def tables(n):
    if n == 0:
        return (0, 1)
    m = tables(n-1)
    return tuple(a | (b << (1 << (n-1))) for a in m for b in m if not a & ~b)


@cache
def costs(n, table):
    if not table or table == (1 << (1 << n))-1:
        return 1, 0
    choices = []
    for j in range(n):
        bit = 1 << j
        pair = [0, 0]
        for x in range(1 << (n-1)):
            y = (x % bit) + 2*bit*(x//bit)
            for b in (0, 1):
                pair[b] |= (table >> (y+b*bit) & 1) << x
        if pair[0] == pair[1]:
            return costs(n-1, pair[0])
        (u, a), (v, b) = [costs(n-1, t) for t in pair]
        choices.append((u+v, max(1, a+b)))
    return tuple(map(min, zip(*choices)))


def compute(n, t, order=2):
    size, cherries = costs(n, t)
    calls = set()
    def oracle(x):
        demand(0 <= x < 1 << n and x not in calls, 'uncached query')
        calls.add(x)
        return t >> x & 1

    tree, stats = learn(n, size, Fraction(1, 16), oracle, order=order)
    demand(len(calls) == stats['queries'], 'query report')
    demand(all((t >> x & 1) == predict(tree, x) for x in range(1 << n)), 'word mismatch')
    outputs = list(leaves(tree))
    demand(len(outputs) == stats['leaves'] >= size, 'sharing')
    bound = 1 if cherries <= 1 else 9*scale(order)*(cherries-1).bit_length()
    demand(stats['fee'] <= bound, 'root fee')
    if cherries:
        signs = [0, 0]
        for x in range(1 << n):
            b = t >> x & 1
            if all(t >> (x ^ (1 << i)) & 1 != b for i in range(n) if x >> i & 1 == b):
                signs[b] += 1
        demand(signs == [stats['negative'], stats['positive']], 'incomplete primes')
    return stats


def census(n, start=0, end=None, order=2):
    out = Counter()
    selected = tables(n)[start:end]
    for t in selected:
        info = compute(n, t, order)
        for k in ('queries', 'leaves', 'slices', 'trials', 'clashes', 'wide_rows',
                  'gaps', 'internal_gaps', 'tiny_holes', 'deletion_holes', 'cuts',
                  'refinements', 'schedule_states', 'control_only', 'dead_trials'):
            out[k] += info.get(k, 0)
        out['any_trial_win'] += bool(info.get('control_wins'))
        out['control_roots'] += info.get('control_root', 0)
        out['triple_roots'] += int(info.get('root_order') == 3)
    return dict(n=n, order=order, targets=len(selected), words=len(selected) << n, **out)


if __name__ == '__main__':
    data = [census(i, order=k) for k in (2, 3) for i in range(6)]
    demand([r['targets'] for r in data] == [2, 3, 6, 20, 168, 7581]*2, 'wrong totals')
    demand(data[5]['clashes'] and data[5]['control_roots'] and data[-1]['triple_roots'],
           'inactive control cases')
    print(json.dumps(data, indent=2, sort_keys=True))
