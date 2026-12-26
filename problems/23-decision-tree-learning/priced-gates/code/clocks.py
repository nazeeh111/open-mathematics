"""Full-horizon and early-stop tests with long, nonuniform lists."""
from collections import Counter
from fractions import Fraction
import json

from budget import Plan, demand
from learner import expand, learn, ratio
from prices import as_list, optimize
from trees import leaves, predict, summary


def lists(n, m):
    # Majority of two mixed lists and a literal, on disjoint blocks.
    # Both first stop values occur.
    a = tuple((1 << j, int(j % 3 == 2)) for j in range(n))
    b = tuple((1 << (j+n), int(j % 4 < 2)) for j in range(m))
    c = ((1 << (m+n), 1),)
    return a, b, c


def direct(n, m):
    chains = lists(n, m)
    blocks = tuple(as_list(sum(i for i, _ in r), r) for r in chains)
    x, y, z = (r[0][0] for r in chains)
    side = (x | y, y | z, x | z)
    area = (1 << (n+m+1))-1
    def bit(word, order):
        for i, stop in order:
            if bool(i & word) == stop:
                return stop
        return 1-order[-1][1]
    def target(word):
        return int(sum(bit(word, c) for c in chains) >= 2)
    return area, (side, side), blocks, target


def small_order():
    # Independently optimize over *every* next fresh bit. A raw bit that
    # does not occur at the start of its list remains a legal candidate.
    from census import costs
    tests = Counter()
    for n in range(1, 5):
        for m in range(1, 5):
            area, rows, blocks, target = direct(n, m)
            N = area.bit_count()
            t = sum(target(x) << x for x in range(area+1))
            _, optimum, _, _ = costs(N, t)
            stat = Counter()
            fee, node = optimize(rows, blocks, 0, N, stat)
            h, mass = expand(Plan(area, node, (), fee, 2), N)
            demand(fee == optimum and not mass and
                   all(predict(h, x) == target(x) for x in range(area+1)), "raw interleaving")
            tests["exact"] += 1
            tests["words"] += area+1
            tests["states"] += stat["plan_states"]
    return dict(tests)


def long_order(grouped=False):
    area, rows, blocks, f = direct(121, 125)
    # This checks the local machinery on known slots with a deliberately
    # short horizon, without passing them to the membership-only learner.
    stats = Counter()
    d = 14
    groups = (sum(p.area & -p.area for p in blocks),) if grouped else None
    fee, node = optimize(rows, blocks, 0, d, stats, groups)
    raw = Plan(area, node, (), fee, 2)
    tree, mass = expand(raw, d)
    count, depth = summary(tree)
    observed = 0
    for pins, ones, label in leaves(tree):
        lo, hi = f(ones), f(ones | (area ^ pins))
        if lo == hi:
            demand(lo == label, "settled leaf wrong")
        else:
            demand(pins.bit_count() == d and label == 0, "unfinished leaf")
            observed += 1
    demand(Fraction(observed, 1 << d) == mass and 0 < mass <= Fraction(2**fee)*Fraction(3,4)**d,
           "mass certificate")
    return dict(n=area.bit_count(), horizon=d, rank_bound=fee, leaves=count,
                depth=depth, open_leaves=observed, unfinished=str(mass), **stats)


def seen_again():
    # A non-literal list side can still participate in disjoint substitution.
    # Test that only the oracle is supplied and all words are reproduced.
    area, _, _, f = direct(4, 5)
    t, log = learn(area.bit_count(), 2**area.bit_count(), Fraction(1, 64), f)
    demand(all(predict(t, x) == f(x) for x in range(area+1)), "list recovery")
    demand(log["lists"] >= 2, "list compiler not reached")
    return log


def tiny_mass():
    from decimal import Decimal
    # One open leaf on an AND chain of length 14287 at depth 14286.
    z = Fraction(1, 1 << 14286)
    a, b = ratio(z).split("/")
    demand(a == "1" and len(b) == 4301 and Decimal(b) == z.denominator,
           "mass denominator was rounded or truncated")
    return len(b)


if __name__ == "__main__":
    print(json.dumps(dict(limits=long_order(), grouped=long_order(True),
                          order=small_order(), hidden=seen_again(),
                          denominator_digits=tiny_mass()),
                     sort_keys=True, indent=2))
