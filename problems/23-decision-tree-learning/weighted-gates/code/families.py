"""Hidden instances beyond a uniform bound on the number of large gates."""
from fractions import Fraction
from collections import Counter
import json
from preferred import compile_tree, build
from recover import identify, paid_depth, narrow, Instance
from core import Oracle, bits, predict, require, shape, run, support, Expression
from pair_checks import blocked
from prices import unfold
from scheduler import literal
from structure import extremal


def tower(m, levels):
    """A single continuation on a graph with 2m+2 vertices."""
    edge = blocked(m)
    a = (1 << m)-1
    n = levels*(2*m+1)+1

    def test(x):
        for _ in range(levels):
            if not (x & 1):
                return edge((x >> 1) & ((1 << (2*m))-1))
            if (x >> 1) & a:
                return True
            x >>= 2*m+1
        return bool(x & 1)

    return n, 2+levels*(4*m*m+m), test


def check_tree(t, val, n, eps):
    allbits = (1 << n)-1
    stack = [(t, 0, 0)]
    count = total = uncertain = 0
    while stack:
        item, fixed, ones = stack.pop()
        if type(item) is bool:
            count += 1
            size = 1 << (n-fixed.bit_count())
            total += size
            upper = ones | (allbits ^ fixed)
            if val(ones) != item or val(upper) != item:
                uncertain += size
        else:
            j, low, high = item
            require(not (fixed & j) and j & allbits == j)
            stack.extend(((low, fixed | j, ones), (high, fixed | j, ones | j)))
    require(total == 1 << n and uncertain <= eps*total)
    require(shape(t)["leaves"] == count)
    return dict(points=total, uncertain=uncertain, shape=shape(t))


def verify(n, s, f, d=2, k=2):
    seen = set()

    def oracle(x):
        require(0 <= x < 1 << n and x not in seen)
        seen.add(x)
        return f(x)

    eps = Fraction(1, 64)
    g, receipt = identify(n, s, oracle, d, k)
    require(len(seen) == receipt.events["membership"])
    result, log = compile_tree(g, s, eps, d, k)
    checked = check_tree(result, f, n, eps)
    if n <= 15:
        require(all(predict(result, x) == f(x) == g.evaluate(x) for x in range(1 << n)))
        checked["full"] = True
    else:
        checked["full"] = False
    stats = dict(n=n, s=s, depth=paid_depth(g, d), terms=len(g.terms),
                 calls=len(seen), checks=checked, plan=log)
    return stats


def cap_trial(m):
    n = 2*m
    mask = (1 << n)-1

    def target(x):
        return x.bit_count() >= 3 or any(x >> (2*i) & 3 == 3 for i in range(m))

    # Read pairs, stopping at a full pair or at the third one.
    a, b, c = 1, 1, 1
    for _ in range(m):
        a, b, c = a+2*b+1, b+2*c+1, c+2
    require((1 << m) > a+1)
    ask = Oracle(target)
    z = Instance(ask, mask, 0, set())
    # Exercise a provisional gate before any of its terms are protected.
    t = narrow(z, 2, a)
    require(isinstance(t, tuple) and t[0] and t[1].bit_count() == 3)
    require(ask.events["dual_cap"] == 1 and ask.events["failed_width"] == 1)
    return dict(n=n, size=a, capped=a+1, unrestricted=1 << m,
                new_pins=t[1].bit_count(), counts=dict(ask.events))


def two_branches():
    def switch(x):
        return bool(x & 1 and x & 2 or x & 1 and x & 4 or x & 2 and x & 8)

    def target(x):
        z = (int(switch(x)) | (2 if switch(x >> 4) else 0) | ((x >> 8) << 2))
        return blocked(4)(z)

    out = verify(14, 1 << 14, target)
    require(out["plan"]["height"] == 2 and out["plan"]["log"]["paid_slots"])
    return out


def mixed():
    def target(x):
        if x & 1:
            return x > 1
        return blocked(4)(x >> 1)

    out = verify(9, 1 << 9, target)
    require(out["plan"]["log"]["decisions"])
    return out


def horizons():
    # Run the same graph at short artificial horizons so that an interrupted
    # request is visible even though the theorem allows much longer runs.
    f = blocked(4)
    domain = (1 << 8)-1
    g = Expression(tuple(sorted(extremal(domain, f))))
    sizes = []
    for h in range(1, 9):
        counts = Counter()
        env = {i: literal(i) for i in bits(support(g.terms))}
        plan = run(build(g, env, 2, 2, h, counts))
        tree, used, unknown = unfold(plan, h, plan.fee*plan.scale)
        actual = sum(f(x) != predict(tree, x) for x in range(256))
        require(actual <= 256*unknown)
        sizes.append(dict(h=h, interrupted=counts["interrupted"], errors=actual,
                          unresolved=str(unknown), used=used, leaves=shape(tree)["leaves"]))
    require(sizes[0]["interrupted"] and sizes[-1]["errors"] == 0)
    return sizes


def graph_cases():
    rows = []
    for m in (4, 5, 6):
        n = 2*m
        g = blocked(m)
        for dual in (False, True):
            def val(x):
                return not g(x ^ ((1 << n)-1)) if dual else g(x)
            r = verify(n, 4*m*m, val)
            require(bool(r["plan"]["log"]["reversals"]) == dual)
            rows.append(dict(dual=dual, **r))
    return rows


if __name__ == "__main__":
    towers = [verify(*tower(4, h)) for h in range(1, 5)]
    require(all(x["plan"]["height"] == 1 and x["depth"] == i
                for i, x in enumerate(towers, 1)))
    print(json.dumps(dict(tower=towers, two=two_branches(), dominant=mixed(),
                          graphs=graph_cases(), cap=cap_trial(12), short=horizons()),
                     sort_keys=True, indent=2))
