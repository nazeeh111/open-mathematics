"""Compare every admissible marked set with unrestricted raw optima."""
from collections import Counter
from itertools import product
import json
from marked import factor, group
from coefficients import MENU, combined
from core import Expression, bits, require, predict
from laboratory import atom, budget, logical
from optimum import optimum, truth
from parse_costs import marks, embed
from prices import unfold, width
from scheduler import construct
from structure import tables


def verify(arity, limit):
    count = Counter()
    full = (1 << arity)-1
    gates = [(t, logical(arity, t)[1], marks(t, full)) for t in tables(arity)
             if logical(arity, t)[0] == full]
    for spec in product(range(len(MENU)), repeat=arity):
        if sum(MENU[i][0] for i in spec) > limit:
            continue
        images, n, offsets, costs = combined(spec)
        slots = [1 << i for i in offsets]
        active = {}
        for j, num in enumerate(spec):
            h = construct(atom(*MENU[num], shift=offsets[j]), n, Counter())
            v, p, q = costs[j][2:]
            if v >= 2:
                h.fee = (v**7 * p * q).bit_length()-7
                require(h.fee >= 1)
            active[slots[j]] = h
        for t, signed, sets in gates:
            f = sum(((t >> y) & 1) << x for x, y in enumerate(images))
            opt = optimum(n, f)
            if opt.v < 2:
                continue
            k = max(2, min(width(signed, b) for b in (True, False)))
            gate = Expression(tuple((b, embed(c, slots)) for b, c in signed))
            for marked in sets:
                mask = (1 << n)-1
                selected = embed(marked, slots)
                for i, h in active.items():
                    h.scale = factor(k) if selected & i else 1
                plan = group(gate, active, mask, n, k, count, selected)
                require(plan.scale == factor(k))
                budget(opt, plan.fee)
                tree, used, lost = unfold(plan, n, plan.scale*plan.fee)
                require(lost == 0 and truth(n, lambda x: predict(tree, x)) == f)
                require(used >= opt.rank)
                count["runs"] += 1
                count["points"] += 1 << n
                if marked.bit_count() > 1:
                    # Test the accounting again with shortened answer histories.
                    for h in (1, min(3, n)):
                        record = Counter()
                        short = group(gate, active, mask, h, k, record, selected)
                        budget(opt, short.fee)
                        out, _, mass = unfold(short, h, short.scale*short.fee)
                        errors = (truth(n, lambda x: predict(out, x)) ^ f).bit_count()
                        require(errors <= mass*(1 << n))
                        count["short"] += 1
                        count["truncated"] += int(mass > 0)
                        count["short_exits"] += record["interrupted"]
    return dict(arity=arity, limit=limit, **count)


if __name__ == "__main__":
    print(json.dumps([verify(3, 7), verify(4, 6)], sort_keys=True, indent=2))
