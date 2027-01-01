"""Compare the weighted high game with a direct truth-table recursion."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from types import SimpleNamespace

import paired
from trees import bits, demand
from verify import functions
from verify_gates import direct_primes
from verify_pair_votes import emit


def reference(table, price, weights, budget):
    """Try every next variable, including ones that have become irrelevant.
    Delete the column entirely from the table on the recursive calls.
    """
    @cache
    def solve(t, names, room):
        if min(t) == max(t):
            return 0
        best = None
        for j, i in enumerate(names):
            if weights[i] > room:
                continue
            children = []
            for b in (0, 1):
                u = tuple(v for x, v in enumerate(t) if x >> j & 1 == b)
                below = solve(u, names[:j]+names[j+1:], room-weights[i])
                if below is None:
                    break
                children.append(below)
            if len(children) == 2:
                cost = price[i] + max(children)
                best = cost if best is None else min(cost, best)
        return best

    return solve(table, tuple(sorted(price)), budget)


def verify(table, rows, price, d, cap, stats):
    wanted = reference(table, price, d, cap)
    sol, used = paired.game(rows, price, cap, d)
    actual = sol[0] if sol else None
    demand(actual == wanted, 'independent optimum')
    area = sum(price)
    counted = sum(sum(q*w for q, w in zip(mask, d.values())) <= cap
                  for mask in product((0, 1, 1), repeat=len(d)))
    demand(used <= counted == paired.states(area, d, cap), 'weighted status count')
    stats.update(trials=1, states=used, allowed=counted)
    if sol is None:
        stats['infeasible'] += 1
        return
    worst = zero = 0
    for x, label in enumerate(table):
        pos = sol[1]
        seen = bill = weight = 0
        while isinstance(pos, tuple):
            i = pos[0]
            demand(i in d and not i & seen, 'repeated game question')
            bill += price[i]
            weight += d[i]
            seen |= i
            pos = pos[1 + bool(x & i)]
        demand(pos == label and weight <= cap, 'weighted plan')
        worst = max(worst, bill)
        if not label:
            zero = max(zero, bill)
        stats['words'] += 1
    demand(worst == zero == actual, 'zero path maximum')
    # The separate component budgets are allowed to reuse the same cap.
    if 0 not in rows:
        subtotal = 0
        for component, _ in paired.components(rows):
            local, _ = paired.game(component, price, cap, d)
            demand(local is not None, 'component feasibility')
            subtotal += local[0]
        demand(subtotal <= actual, 'disjoint comparison')
        stats['component_savings'] += int(subtotal < actual)


def exhaustive():
    for n in range(5):
        names = list(bits((1 << n)-1))
        counts = Counter()
        for value in functions(n):
            tab = tuple((value >> j) & 1 for j in range(1 << n))
            rows = tuple(sorted(direct_primes(tab, 1)))
            for index in range(3):
                d = {i: 1+((k+index) % (index+1)) for k, i in enumerate(names)}
                price = {i: 1+(2**k+index*3*k) % 13 for k, i in enumerate(names)}
                for cap in range(sum(d.values())+1):
                    verify(tab, rows, price, d, cap, counts)
            counts['functions'] += 1
        emit(dimension=n, **counts)


def selected():
    # Three controls. With exactly two on, one block of three matters.
    # All three on force one. No fee-24 question fits the early threshold.
    rows = (7, 3 | (7 << 3), 5 | (7 << 6), 6 | (7 << 9))
    h = 12
    area = (1 << h)-1
    price, budget, horizon = 24, 6, 11
    slots = {i: SimpleNamespace(fee=price) for i in bits(area)}
    d = {i: 1 for i in slots}
    expected = sum(comb(h, j)*2**j for j in range(budget+1))
    demand(expected == paired.states(area, d, budget) <= 3**horizon < 3**h, 'state cap')
    actions = []
    data = Counter()

    def trial(x, cap):
        calls = []
        def read(i):
            demand(i not in calls, 'double test')
            calls.append(i)
            return int(bool(x & i))
        ok = paired.finish(rows, slots, read, cap, data, d, budget, actions)
        demand(ok == any(x & p == p for p in rows), 'control formula')
        return calls

    chosen = trial(0, horizon)
    demand(data['weighted'] == 1 and not data['fallbacks'], 'capped table missing')
    demand(actions == [('game', area, horizon, data['states'], 144)], 'game value')
    after = Counter(data)
    size = actions[0][3]
    direct = trial(area, 1)
    demand(data['fallbacks'] == 1 and data['states'] == after['states'], 'fallback path')
    # Verify the full logical answer cube by traversal of one stored plan.
    game, replayed = paired.game(rows, {i: price for i in slots}, budget, d)
    demand(size == replayed and game[0] == 144, 'different table')
    depths = Counter()
    for x in range(1 << h):
        node = game[1]
        paid = 0
        while isinstance(node, tuple):
            demand(not paid & node[0], 'repeat')
            paid |= node[0]
            node = node[1+bool(x & node[0])]
        demand(node == any(x & p == p for p in rows), 'cube')
        depths[paid.bit_count()] += 1
    demand(max(depths) == budget, 'weighted depth')
    emit(slots=h, full=3**h, cap=3**horizon, allowed=expected, visited=size,
         optimal=game[0], zero_history=chosen, direct_history=direct, histogram=depths,
         words=1 << h)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('exhaustive', 'selected'))
    {'exhaustive': exhaustive, 'selected': selected}[cli.parse_args().mode]()
