"""A nonintegral cover inside a true marked gate, in both orientations."""
from collections import Counter
from fractions import Fraction
import json

from learner import group, learn, scale_of, unfold
from intervals import Cell, fractional
from core import Expression, predict, require, shape
from laboratory import atom
from optimum import optimum, truth
from scheduler import construct, literal
from structure import extremal


def target(x):
    # Three side bits, then two majority gates on triples.
    q = (x & 7).bit_count()
    y = (x & 56).bit_count() >= 2
    z = (x & 448).bit_count() >= 2
    return q == 3 or (y and (q >= 2 or (q == 1 and z)))


def hard(x):
    # The extra slot blocks recovery by dominant tests.
    return target(x) or bool(x & 512 and
                             ((x & 448).bit_count() >= 2 or (x & 7).bit_count() >= 2))


def hidden(reverse, trim):
    def f(x):
        return not hard(1023 ^ x) if reverse else hard(x)
    best = optimum(10, truth(10, f))
    seen = set()

    def ask(x):
        require(0 <= x < 1024 and x not in seen)
        seen.add(x)
        return f(x)

    tree, r = learn(10, best.leaves, Fraction(1, 8), ask, trim=trim)
    p = r["compiler"]
    err = sum(predict(tree, x) != f(x) for x in range(1024))
    require(p["log"]["fractional"] >= 1 and p["log"]["dual"] == int(reverse))
    require(r["oracle"]["membership"] == len(seen))
    require(Fraction(err, 1024) <= Fraction(p["missing"]) <= Fraction(1, 16))
    if not trim:
        require(err == 0)
    return dict(dual=reverse, trimmed=trim, wrong=err, optimum=best._asdict(),
                tree=shape(tree), calls=len(seen), compiler=p)


def varied_price():
    # Four points. Row i covers every point but i and the costs are 1,2,2,2.
    points = (1, 2, 4, 8)
    charges = {1: 0, 2: 1, 4: 1, 8: 1}
    cover, q = fractional(points, points, charges)
    require(all(sum(c for n, c in cover.items() if not n & x) >= q for x in points))
    # All four primal coordinates equal 1/3. Dual 4/3 at the first
    # point and 1/3 elsewhere attains 7/3 with every constraint tight.
    dual = {i: 4 if i == 1 else 1 for i in points}
    require(all(sum(dual[j] for j in points if j != i) == 3*(1 << charges[i])
                for i in points))
    require(sum(dual.values()) == sum(1 << charges[i] for i in points) == 7)
    fee = Fraction(sum(v << charges[n] for n, v in cover.items()), q)
    require(Fraction(7, 3) <= fee <= Fraction(14, 3))
    return dict(optimum="7/3", achieved=str(fee), denominator=q, cover=cover)


def bare(x):
    return target((x & 7) | (56 if x & 8 else 0) | (448 if x & 16 else 0))


def check():
    terms = tuple(sorted(extremal(31, bare)))
    cell = Cell(terms, 24)
    masks, items = cell.masks(), cell.conflicts()[24]
    weights, denominator = fractional(items, masks, {i: 0 for i in masks})
    require(set(items) == set(masks) == {1, 2, 4})
    require(all(2*weights[q] == denominator for q in masks))
    # At least two integral sets are needed. Dual weight 1/2 on each
    # point certifies the fractional minimum and the constructed solution.
    require(all(sum(not n & x for x in items) == 2 for n in masks))
    log = Counter()
    plans = {i: literal(i) for i in masks}
    for i, shift in ((8, 3), (16, 6)):
        plans[i] = construct(atom(3, 232, shift), 9, Counter())
    h = group(Expression(terms), plans, 511, 9, 3, log, 24)
    t, cost, lost = unfold(h, 9, scale_of(h)*h.fee)
    require(not lost and all(predict(t, x) == target(x) for x in range(512)))
    require(log["fractional"] > 0)
    runs = [hidden(a, b) for a in (False, True) for b in (False, True)]
    return dict(varied=varied_price(), points=items, rows=masks, numerators=weights, denominator=denominator,
                integer=2, manual=dict(trace=dict(log), tree=shape(t), used=cost),
                hidden=runs)


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
