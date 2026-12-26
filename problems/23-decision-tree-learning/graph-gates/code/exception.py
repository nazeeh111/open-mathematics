"""Regression for a necessary change of test order and a constant pin failure."""
from collections import Counter
import json

from learner import Plan, gate, reduce_terms, require, trial, unfold
from core import Expression, predict
from laboratory import atom
from optimum import optimum, truth
from optima import bank
from scheduler import construct, selector


def verify():
    def j(x):
        return x & 3 == 3 or x & 12 == 12

    def f(x):
        return j(x) and x & 48 == 48

    u, w = truth(4, j), truth(6, f)
    q = optimum(4, u)
    p = optimum(6, w)
    require(q[2:] == p[2:] == (2, 4, 3))
    child = construct(atom(4, u), 6, Counter())
    child.fee = bank(q).bit_length()-221
    require(child.fee == 355 and 1 << (child.fee+221) > bank(p))
    pair = construct(atom(2, 8, shift=4), 6, Counter())
    conjunction = Expression(((True, 17), (False, 1), (False, 16)))
    active = {1: child, 16: pair}
    counts = Counter()
    dominant = selector(child, Plan(False, 0, 0), pair, 63, counts)
    require(counts["reordered"] == 1)
    reduced = reduce_terms(conjunction.terms, 1, 0)
    require(trial(reduced, active, False, counts) == (0, False))
    graph = gate(conjunction, active, 63, 6, 2, counts)
    require(counts["protected"] == 1)
    raw_fee, _ = trial(conjunction.terms, active, False, counts)
    require(raw_fee > child.fee)
    for plan in (dominant, graph):
        require(plan.fee == 355)
        tree, _, lost = unfold(plan, 6, plan.fee)
        require(lost == 0 and truth(6, lambda x: predict(tree, x)) == w)
    return dict(cherries=p.v, zero=p.u0, one=p.u1, limit=child.fee,
                unprotected=raw_fee, inputs_per_order=64, pins=counts["protected"],
                swaps=counts["reordered"], failure=list(reduced))


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, indent=2))
