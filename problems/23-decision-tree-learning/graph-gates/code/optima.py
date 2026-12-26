"""Independent profiles and minimax costs, including arbitrary interleavings.

Only the checker has tables, representations of the test targets and
access to the raw optimum. All computations use integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json

from learner import (POWER, bits, gate, plan_y, require, split, subs, unfold, width)
from coefficients import MENU, combined
from core import Expression, predict
from laboratory import atom, logical
from optimum import embed, optimum, truth
from scheduler import construct, enabling
from structure import tables


def bank(cost):
    return cost.v**(POWER-80)*(cost.u0*cost.u1)**40


def direct_profiles(g, x, y):
    """Find the maximal elements separately in every fiber of the residual."""
    seen = []
    for j in subs(x):
        if g.outputs(j):
            continue
        a = sum(i for i in bits(y) if g.outputs(j | i))
        if not any(not g.outputs(j | t) and all(not g.outputs(j | t | i)
                                               for i in bits(y ^ a))
                   for t in bits(x ^ j)):
            seen.append((j, a))
    return sorted(seen)


def minimax(g, j, y, prices):
    """The literal recursion on the table, without matching or graph reductions."""
    @lru_cache(None)
    def solve(ones, free):
        if g.outputs(ones) == g.outputs(ones | free):
            return 0
        return min(prices[i]+max(solve(ones, free ^ i),
                                 solve(ones | i, free ^ i)) for i in bits(free))
    return solve(j, y)


def check(g, active, costs, parent, events):
    flip = width(g.terms, True) > 2
    require(width(g.terms, not flip) <= 2)
    t = tuple(sorted((b != flip, m) for b, m in g.terms))
    f = Expression(t)
    x = sum(i for i, h in active.items() if flip in h.free_labels)
    h = split(t, x)
    a = {i: v.fee+1 for i, v in active.items()}
    prices = {i: v.fee for i, v in active.items()}
    profiles = direct_profiles(f, x, h.y)
    require(sorted(h.profiles()) == profiles)
    events["dual"] += int(flip)
    events["profiles"] += len(profiles)
    events["maximum"] = max(events["maximum"], len(profiles))
    events["variation"] += int(len(set(m for _, m in profiles)) > 1)
    giant = [i for i, c in costs.items() if 2*c.v > parent.v]
    require(len(giant) <= 1)
    guard = bool(giant and enabling(g, active, giant[0]) is not None)
    events["exempt"] += int(guard)
    largest = moment = 0
    for j, m in profiles:
        d = minimax(f, j, h.y, a)
        lower = minimax(f, j, h.y, prices)
        achieved, _ = plan_y(active, m, h.residual(m), flip, events)
        require(lower <= achieved <= d)
        events["exact"] += int(achieved == lower)
        e = d+m.bit_count()
        largest = max(largest, e)
        # Round the fourth moment exponent up individually. This makes
        # the empirical comparison stricter than the claimed inequality.
        moment += 1 << ((e+127)//128)
    require(moment <= (4*parent.v)**4)
    if not guard:
        require((1 << (largest+253)) <= bank(parent))
    events["gates"] += 1


def verify(arity, limit):
    events, logs = Counter(), Counter()
    mask = (1 << arity)-1
    gates = [(t, signs) for t in tables(arity)
             for m, signs in (logical(arity, t),)
             if m == mask and min(width(signs, s) for s in (True, False)) <= 2]
    for spec in product(range(len(MENU)), repeat=arity):
        if sum(MENU[i][0] for i in spec) > limit:
            continue
        images, n, offsets, costs = combined(spec)
        slots = sum(1 << i for i in offsets)
        active = {}
        for j, num in enumerate(spec):
            h = construct(atom(*MENU[num], shift=offsets[j]), n, Counter())
            if costs[j].v >= 2:
                h.fee = bank(costs[j]).bit_length()-221
            active[1 << offsets[j]] = h
        for t, signed in gates:
            raw = sum(((t >> x) & 1) << i for i, x in enumerate(images))
            best = optimum(n, raw)
            if best.v < 2:
                continue
            g = Expression(tuple((b, embed(slots, c)) for b, c in signed))
            check(g, active, dict(zip(bits(slots), costs)), best, events)
            h = gate(g, active, (1 << n)-1, n, 2, logs)
            require((1 << (h.fee+220)) <= bank(best))
            tree, used, lost = unfold(h, n, h.fee)
            require(lost == 0 and best.rank <= used <= h.fee)
            require(truth(n, lambda x: predict(tree, x)) == raw)
            events["points"] += 1 << n
            if events["gates"] % 17 == 0:
                cut = n//2
                tree, used, lost = unfold(h, cut, h.fee)
                actual = sum(int(predict(tree, x)) ^ ((raw >> x) & 1)
                             for x in range(1 << n))
                require(actual <= (1 << n)*lost and used <= h.fee)
                events["prefixes"] += 1
    return dict(arity=arity, limit=limit, checks=dict(events), plans=dict(logs))


if __name__ == "__main__":
    print(json.dumps([verify(m, n) for m, n in ((2, 6), (3, 7), (4, 7))],
                     sort_keys=True, indent=2))
