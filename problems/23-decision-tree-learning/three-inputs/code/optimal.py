"""Check the raw cherry bound, the logical comparison and the emitted tree."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json

from learner import group, scale_of, unfold, width
from intervals import allowed
from coefficients import MENU, combined
from core import Expression, bits, predict, require, subs
from laboratory import atom, logical
from optimum import embed, full, optimum, split, truth
from scheduler import construct
from structure import tables


@lru_cache(None)
def weighted(n, t, values):
    if not t or t == full(n):
        return int(not t)
    return min(c*sum(weighted(n-1, z, values[:i]+values[i+1:])
                     for z in split(n, t, 1 << i)) for i, c in enumerate(values))


def expanded(oriented, costs, dual):
    """Collapse disjunctions to literals, other chains to a pair of bits."""
    # A 0-fiber which is a cube is recognized by the independent
    # directional optimum in the appropriate orientation.
    parts = []
    weights = []
    j = 0
    for cost in costs:
        charge = cost.u1 if dual else cost.u0
        size = 2 if cost.v == 1 and charge != 1 else 1
        parts.append(((1 << size)-1) << j)
        weights.extend([cost.v]*size)
        j += size

    def virtual(x):
        z = sum(1 << i for i, pair in enumerate(parts) if x & pair == pair)
        return (oriented >> z) & 1
    return weighted(j, truth(j, virtual), tuple(weights)), j > len(costs)


def verify(arity, specs, gates=None):
    stats, log = Counter(), Counter()
    full_slots = (1 << arity)-1
    inputs = tables(arity) if gates is None else gates
    functions = [(t, logical(arity, t)[1]) for t in inputs if logical(arity, t)[0] == full_slots]
    for spec in specs:
        images, n, offsets, costs = combined(spec)
        slots = sum(1 << i for i in offsets)
        plans = {}
        for j, num in enumerate(spec):
            h = construct(atom(*MENU[num], shift=offsets[j]), n, Counter())
            c = costs[j]
            if c.v >= 2:
                h.fee = (c.v**7*c.u0*c.u1).bit_length()-7
                require(not h.chain and h.fee >= 1)
            plans[1 << offsets[j]] = h
        strong = sum(i for i in bits(slots) if not plans[i].chain)
        raw = (1 << n)-1
        for t, signs in functions:
            k = max(2, min(width(signs, b) for b in (True, False)))
            gate = Expression(tuple((b, embed(slots, c)) for b, c in signs))
            f = sum(((t >> y) & 1) << x for x, y in enumerate(images))
            best = optimum(n, f)
            if best.v < 2:
                continue
            dual = width(signs, True) > k
            oriented = t if not dual else truth(arity, lambda x: not ((t >> (x ^ full_slots)) & 1))
            z = weighted(arity, oriented, tuple(c.v for c in costs))
            require(z <= k*best.v)
            exp, longer = expanded(oriented, costs, dual)
            require(exp <= 2*k*best.v)
            stats['with_pairs'] += int(longer)
            stats['changed'] += int(exp != z)
            stats["comparisons"] += 1
            stats["tight"] += int(z == k*best.v)
            for marks in subs(strong):
                if not marks or marks == slots or not allowed(gate.terms, marks):
                    continue
                h = group(gate, plans, raw, n, k, log, marks)
                budget = scale_of(h)*h.fee
                require(1 << (h.fee+6) <= best.v**7*best.u0*best.u1)
                out, worst, loss = unfold(h, n, budget)
                require(loss == 0 and best.rank <= worst <= budget)
                require(truth(n, lambda x: predict(out, x)) == f)
                stats["plans"] += 1
                stats["words"] += 1 << n
                if stats["plans"] % 13 == 1:
                    prefix = n//2
                    a = group(gate, plans, raw, prefix, k, log, marks)
                    require(1 << (a.fee+6) <= best.v**7*best.u0*best.u1)
                    out, worst, loss = unfold(a, prefix, a.fee*scale_of(a))
                    errors = (truth(n, lambda x: predict(out, x)) ^ f).bit_count()
                    require(errors <= loss*(1 << n))
                    stats["prefixes"] += 1
    require(stats["plans"] > 0)
    return dict(arity=arity, counts=dict(stats), operations=dict(log))


if __name__ == "__main__":
    specs = [a for a in product(range(len(MENU)), repeat=4)
             if 3 in a and sum(MENU[t][0] for t in a) <= 7]
    print(json.dumps([
        verify(4, specs), verify(4, [(3, 3, 0, 0)]),
        verify(4, [(3, 3, 3, 0)], [t for i, t in enumerate(tables(4)) if i % 6 == 2])
    ], indent=2, sort_keys=True))
