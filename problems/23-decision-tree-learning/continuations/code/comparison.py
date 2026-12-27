"""Exact local fee optima by two implementations on truth tables.

In these two finite games nonchains are formal bits with the stated request
fees. No claim about optimum *raw* leaf count is made. The 26-bit test in
example.py uses actual blocks instead of these formal requests.
"""
from collections import Counter
from functools import cache
import json

from example import gate, small
from catalogue import catalogue, profiles, subsets, families
from learner import Allowed, demand, direct, schedule
from controls_test import primes
from slot_search import Action, Plan


def costs(values, n, fees, allowed):
    """A separate interval recursion. No schedules or prime lists are read."""
    full = (1 << n)-1
    bad = 10000

    @cache
    def solve(l, u):
        if values[l] == values[u]:
            return 0
        touched = 15 & ~(u ^ l)
        score = bad
        for k in range(n):
            i = 1 << k
            if not (u ^ l) & i or ((touched | i) & 15) not in allowed:
                continue
            a, b = solve(l, u ^ i), solve(l | i, u)
            if fees[k]:
                best = max(a, b) + fees[k]
            else:
                best = max(a, b) + int(a == b)
            score = min(score, best)
        return score

    return solve(0, full)


def run(n, f, fees, wanted, role):
    values = [f(x >> 4, *(x >> i & 1 for i in range(4))) for x in range(1 << n)]
    parts = tuple(1 << i for i in range(n))
    demand(all(values[x] <= values[x | i] for x in range(1 << n) for i in parts),
           'nonmonotone test case')
    controls = ((1 << n)-1) ^ 15
    sections = []
    for i in range(1 << (n-4)):
        selected = sum(j for j in (1, 2, 4, 8)
                       if any(values[16*i+x] != values[16*i+(x ^ j)] for x in range(16)))
        sections.append(selected)
    demand(max(s.bit_count() for s in sections) == 3, 'section width')
    full = set(range(16))
    one = {a for a in full if any(not a & ~s for s in sections)}
    pair = primes(n, sum(val << x for x, val in enumerate(values)))
    child = [Plan(Action(i, 0, 0, 1), fee) if fee else direct(((i, None),))
             for i, fee in zip(parts, fees)]
    stats = Counter()
    family = catalogue(pair, controls, parts, child, 12, stats)
    raw_fees = {i: p.fee for i, p in zip(parts, child) if not p.chain}
    groups = families(profiles(pair, controls), controls, raw_fees,
                      15 ^ sum(raw_fees), 12, Counter())
    covers, common, supports = groups
    demand(supports == set(sections), 'discrepancy in the supports')
    demand(one < family <= full, 'no extra possibilities')
    disabled = subsets(covers, {0}, supports) if role == 'conflict' else subsets({0}, common, supports)
    result = {}
    for name, legal in (('support', one), ('disabled', disabled), ('catalogue', family), ('all', full)):
        expected = costs(values, n, fees, legal)
        plan = schedule(pair, parts, child, Allowed(controls, legal), n, stats)
        demand(plan and plan.fee == expected, 'Bellman disagreement')
        result[name] = expected
        if name != 'catalogue':
            continue
        calls = {p: i for p, i in zip(child, parts)}
        crossed = 0
        for x in range(1 << n):
            seen = charge = 0
            cur = plan.root
            while not isinstance(cur, int):
                demand(cur is not None, 'early cutoff in formal game')
                if isinstance(cur.source, Plan):
                    i = calls[cur.source]
                    charge += cur.source.fee
                else:
                    i = cur.source
                    charge += int(bool(x & i) != cur.guess)
                demand(not seen & i, 'repeated request')
                seen |= i
                cur = cur.right if x & i else cur.left
            crossed += int((seen & 15) not in one)
            demand(cur == values[x] and charge <= expected and (seen & 15) in legal, 'bad walk')
        demand(crossed > 0, 'actual paths never left one support')
    demand([result[k] for k in ('support','disabled','catalogue','all')] == wanted,
           'failed negative control or optimum')
    return dict(role=role, fees=fees, optima=result, covers=sorted(covers),
                common=sorted(common), supports=sorted(supports), extended_words=crossed,
                words=len(values), old_masks=len(one), new_masks=len(family))


if __name__ == '__main__':
    data = [run(8, gate, (4, 2, 3, 2, 0, 0, 0, 0), [10, 10, 9, 9], 'conflict'),
            run(6, small, (6, 0, 0, 0, 0, 0), [8, 8, 7, 7], 'matching')]
    print(json.dumps(data, indent=2, sort_keys=True))
