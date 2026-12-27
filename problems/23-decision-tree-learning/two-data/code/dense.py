"""Dense address families. Test returned plans and independent address tables."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb

from learner import (bits, demand, learn, recover, controls, supports, union)
from trees import summary, predict


def hidden(count, block, mixed):
    # Six address bits, with each three-bit set naming one data function.
    # Reserve one address per data bit, so any two positions can be distinguished.
    triples = tuple(combinations(range(count), 3))
    middle = [x for x in range(64) if x.bit_count() == 3]
    demand(len(triples)+count <= len(middle), 'address capacity')
    cells = dict(zip(middle, range(len(middle))))

    def label(x):
        address = x & 63
        if address not in cells:
            return int(address.bit_count() > 3)
        i = cells[address]

        def data(j):
            return int(((x >> (6+block*j)) & ((1 << block)-1)).bit_count() > block//2)
        if i >= len(triples):
            return data((i-len(triples)) % count)
        a, b, c = [data(j) for j in triples[i]]
        if mixed:
            return (a & (b | c)) if i % 2 else (a | (b & c))
        return int(a+b+c >= 2)

    return label


def example(count, block=1, mixed=False):
    label = hidden(count, block, mixed)
    n = 6+count*block
    demand(block in (1, 3), 'unknown data tree')
    # At a middle address evaluate at most three data blocks.
    size = (64+20+4*comb(count, 3)) * (3**3 if block == 3 else 1)
    calls = set()

    def query(x):
        demand(0 <= x < 1 << n and x not in calls, 'query')
        calls.add(x)
        return label(x)

    tree, stats = learn(n, size, Fraction(1, 8), query, order=3)
    count_out, depth = summary(tree)
    demand(count_out == stats['leaves'] and len(calls) == stats['queries'], 'accounting')
    wrong = sum(label(x) != predict(tree,x) for x in range(1 << n))
    demand(wrong == 0, 'actual word mismatch')
    demand(stats['root_order'] == 3, 'did not use ternary support space')
    return dict(n=n, block=block, count=count, mixed=mixed, size=size, errors=wrong,
                paths=count_out, depth=depth, queries=len(calls), fee=stats['fee'],
                root=stats['root_order'], states=stats['schedule_states'],
                trial=stats['planning_budget'], width=stats.get('max_data_family',0))


def exact_search():
    # Compare control optima of orders two and three on complete logical lists.
    f = hidden(5, 1, False)
    pair = recover(11, 124, f, Counter(), 3)
    demand(union(pair[1]) == 2047, 'fully relevant')
    prices = dict.fromkeys(bits(2047), 1)
    out = {}
    for k in (2, 3):
        stats = Counter()
        for b in range(12):
            got, z = controls(pair, prices, b, stats, k)
            demand(z is None, 'gap on a full quotient')
            if got is not None:
                legal = supports(pair, got, k)
                demand(b == got.bit_count(), 'slack optimum')
                out[str(k)] = dict(cost=b, mask=got, usable=len(legal), **stats)
                break
    # 5 singleton data + 10 pairs + 10 triples + empty.
    demand(len(supports(pair, 63, 3)) == 26, 'missing eligible support')
    demand(out['2']['cost'] == 9 and out['3']['cost'] == 6, 'control optima')
    return out


if __name__ == '__main__':
    print(json.dumps(dict(optima=exact_search(), examples=[example(5),example(5,1,True),
                                                           example(4,3)]),
                     sort_keys=True, indent=2))
