"""Check the cost of moving matched tests earlier on all small graphs."""
from collections import Counter
from itertools import combinations, product
import json

from learner import bits, packing, plan_y, require, union
from core import Expression
from laboratory import atom
from optima import minimax
from scheduler import construct


def all_graphs(n):
    candidates = [a | b for a, b in combinations(bits((1 << n)-1), 2)]
    for m in range(1, 1 << len(candidates)):
        yield tuple(sorted(candidates[i] for i in range(len(candidates)) if m >> i & 1))


def verify(n, bound):
    count = Counter()
    top = 0
    for edges in all_graphs(n):
        mask = union(edges)
        if mask != (1 << n)-1:
            continue
        expr = Expression(tuple((True, e) for e in edges))
        active = {i: construct(atom(2, 8, 2*(i.bit_length()-1)), 2, Counter()) for i in bits(mask)}
        for prices in product(range(1, bound+1), repeat=n):
            fees = dict(zip(bits(mask), prices))
            for i in active:
                active[i].fee = fees[i]
            cover, early, reserves = packing(edges, fees)
            sets = tuple(reserves.values())
            require(union(sets) == sum(sets))
            for i in bits(early):
                require(reserves[i].bit_count() == fees[i])
            later = union(e for e in edges if e & cover & ~early) & ~cover
            require(later.bit_count() <= sum(fees[i] for i in bits(cover)))
            fee, _ = plan_y(active, 0, edges, False, count)
            optimal = minimax(expr, 0, mask, fees)
            upper = minimax(expr, 0, mask, {i: fees[i]+1 for i in active})
            require(optimal <= fee <= upper)
            top = max(top, fee-optimal)
            count["strict"] += int(optimal < fee)
            count["prices"] += 1
        count["graphs"] += 1
    return dict(n=n, bound=bound, maximum_excess=top, counts=dict(count))


def example():
    edges = (5, 9, 10, 17, 18)
    mask = 31
    expr = Expression(tuple((True, e) for e in edges))
    active = {i: construct(atom(2, 8, 2*(i.bit_length()-1)), 2, Counter()) for i in bits(mask)}
    fees = {i: 1 for i in bits(mask)}
    cover, early, reserves = packing(edges, fees)
    require(cover == 28 and early == 12 and reserves == {4: 1, 8: 2, 16: 0})
    opt = minimax(expr, 0, mask, fees)
    two = minimax(expr, 0, mask & ~early, fees)
    actual = plan_y(active, 0, edges, False, Counter())[0]
    require((opt, two, actual) == (4, 3, 5))
    return dict(edges=edges, cover=cover, early=early, reserves=reserves,
                best=opt, after_two_zeros=two, planned=actual)


if __name__ == "__main__":
    print(json.dumps(dict(extra=example(), census=[verify(n, b) for n, b in
                         ((3, 3), (4, 2), (5, 1))]), indent=2, sort_keys=True))
