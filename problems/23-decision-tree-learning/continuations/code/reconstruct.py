"""Reconstruct the 26-bit example from its disjoint expressions.

The learner itself has no access to the expressions or to the lists below.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path

from example import any_full, each_met, encode, gate
from learn import plan
from learner import bits, demand, hierarchy, chain_partition, lists, controls, quotient, write
from controls_test import primes, valid


def replay():
    address = sum(gate(x >> 4, *(x >> j & 1 for j in range(4))) << x for x in range(256))
    logical = primes(8, address)
    sizes = (8, 4, 6, 4, 1, 1, 1, 1)
    blocks = []
    children = []
    shifts = []
    fees = []
    start = 0
    for j, k in enumerate(sizes):
        shifts.append(start)
        blocks.append(((1 << k)-1) << start)
        if k > 1:
            label = any_full if j in (0, 2) else each_met
            t = sum(label(x, 0, k) << x for x in range(1 << k))
            raw = primes(k, t)
            fees.append(plan(raw, (1 << k)-1, k, k, Counter(), 16).fee)
        else:
            raw = ((1,), (1,))
            fees.append(0)
        children.append(tuple(tuple(row << start for row in side) for side in raw))
        start += k
    require_fees = [4, 2, 3, 2, 0, 0, 0, 0]
    demand(start == 26 and fees == require_fees, 'logical fees')
    pair = [set(), set()]
    for b, rows in enumerate(logical):
        for row in rows:
            factors = [children[i.bit_length()-1][b] for i in bits(row)]
            pair[b].update(sum(s) for s in product(*factors))
    raw = lists(pair)
    demand(list(map(len, raw)) == [378, 227], 'prime counts')
    full = (1 << start)-1
    hierarchy0 = hierarchy(raw, full)
    parts, pure = hierarchy0[full]
    demand(not pure and set(parts) == set(blocks), 'unexpected decomposition')
    pieces = chain_partition(raw, hierarchy0)
    prices = [len(pieces[b]) for b in blocks]
    budget = {1 << j: cost for j, cost in enumerate(prices)}
    choices = [(sum(budget[i] for i in bits(m)), m) for m in range(256)
               if valid(8, address, m, 3)]
    opt = min(c for c, _ in choices)
    top = quotient(raw, parts)
    weights = {1 << r: cost for r, cost in zip(shifts, prices)}
    chosen, gap = controls(top, weights, 4, Counter(), 3)
    demand(gap is None and opt == 4 and chosen == 15 << 22, 'wrong selected address')
    log = Counter()
    result = plan(raw, full, 26, 26, log, 16)
    tree = encode(write(result, full, 26, log))
    check = json.loads(Path(__file__).with_name('tree.json').read_text())
    demand(tree == check and result.fee == 9 and log['new_root'], 'different expanded solution')
    return dict(fees=fees, costs=prices, count=len(choices), optimum=opt,
                minimizers=sorted(m for c, m in choices if c == opt),
                picked=chosen >> 22, leaves=log['leaves'], fee=result.fee,
                positives=len(raw[1]), negatives=len(raw[0]), matches=True)


if __name__ == '__main__':
    print(json.dumps(replay(), indent=2, sort_keys=True))
