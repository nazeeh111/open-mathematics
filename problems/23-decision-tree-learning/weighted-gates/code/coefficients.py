"""Check the weighted sum and the preferred-slot algorithm against all raw splits."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
import json
from preferred import factor, large
from prices import unfold, width
from core import Expression, bits, require, predict
from laboratory import atom, budget, logical
from optimum import optimum, truth
from scheduler import construct
from structure import tables


# The local price oracle is used by the checker, never by the learner.
MENU = ((1, 2), (2, 8), (2, 14), (3, 0xe8), (3, 0xf8), (3, 0xea))


@lru_cache(None)
def combined(spec):
    width = sum(MENU[i][0] for i in spec)
    images = []
    for x in range(1 << width):
        value = off = 0
        for i, order in enumerate(spec):
            r, t = MENU[order]
            u = (x >> off) & ((1 << r)-1)
            value |= ((t >> u) & 1) << i
            off += r
        images.append(value)
    raw = [0]
    for num in spec:
        raw.append(raw[-1]+MENU[num][0])
    costs = [optimum(*MENU[num]) for num in spec]
    return tuple(images), width, tuple(raw[:-1]), tuple(costs)


def verify(arity, cap):
    stats = Counter()
    full = (1 << arity)-1
    logical_gates = [(t, logical(arity, t)[1]) for t in tables(arity)
                     if logical(arity, t)[0] == full]
    for spec in product(range(len(MENU)), repeat=arity):
        if sum(MENU[i][0] for i in spec) > cap:
            continue
        images, n, offsets, costs = combined(spec)
        for t, signed in logical_gates:
            f = sum(((t >> y) & 1) << x for x, y in enumerate(images))
            opt = optimum(n, f)
            for orientation in (True, False):
                k = width(signed, orientation)
                # Each term of the opposite sign is charged for all its slots.
                products = [prod(costs[i.bit_length()-1][3+int(not orientation)]
                                 for i in bits(c)) for b, c in signed if b != orientation]
                require(max(products) <= opt[3+int(not orientation)])
                require(sum(products) <= 2*k*opt.v)
                stats["inequalities"] += 1
                stats["sum_tight"] += int(sum(products) == 2*k*opt.v)
                stats["stronger_false"] += int(sum(products) > k*opt.v)

            # Run each possible preferred slot. Set non-chain fees as high
            # as allowed by the invariant to stress the normalization.
            if opt.v < 2 or arity < 3:
                continue
            k = max(2, min(width(signed, b) for b in (True, False)))
            for i in range(arity):
                mask = (1 << n)-1
                active = {}
                slots = [1 << z for z in offsets]
                for j, num in enumerate(spec):
                    h = construct(atom(*MENU[num], shift=offsets[j]), n, Counter())
                    v, p, q = costs[j][2:]
                    if v >= 2:
                        h.fee = (v**7 * p * q).bit_length()-7
                        require(h.fee >= 1)
                    h.scale = factor(k) if i == j else 1
                    active[slots[j]] = h
                gate = Expression(tuple((b, sum(slots[r.bit_length()-1] for r in bits(c)))
                                        for b, c in signed))
                events = Counter()
                plan = large(gate, active, mask, n, k, events)
                require(plan.scale == factor(k))
                budget(opt, plan.fee)
                tree, used, lost = unfold(plan, n, plan.scale*plan.fee)
                require(lost == 0 and truth(n, lambda x: predict(tree, x)) == f)
                require(used >= opt.rank)
                stats["runs"] += 1
                stats["points"] += 1 << n
                for key in ("conjunctions", "without", "cubes", "noncubes", "reversals"):
                    stats[key] += events[key]
    return dict(arity=arity, cap=cap, **stats)


if __name__ == "__main__":
    print(json.dumps([verify(2, 6), verify(3, 7), verify(4, 6)], sort_keys=True, indent=2))
