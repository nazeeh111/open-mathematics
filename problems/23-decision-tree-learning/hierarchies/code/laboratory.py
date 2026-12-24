"""Raw optima for all unrestricted next probes. No block order is assumed."""
from collections import Counter
from functools import lru_cache
from itertools import product
from fractions import Fraction
import json

from optimum import atomic_first, crosscheck, embed, optimum, truth
from structure import extremal, tables
from core import Expression, bits, predict, require, shape, subs, substitute, support
from scheduler import compile_tree, construct, enabling, expand, learn


@lru_cache(None)
def logical(n, t):
    mask = (1 << n)-1
    signed = extremal(mask, lambda x: bool((t >> x) & 1))
    return support(signed), tuple(sorted(signed))


def gate(children, t):
    k = len(children)
    domain, terms = logical(k, t)
    require(domain == (1 << k)-1)
    names = [support(h.terms) for h in children]
    slots = sum(m & -m for m in names)
    require(slots.bit_count() == k)
    h = Expression(tuple((b, embed(slots, c)) for b, c in terms))
    for i, f in zip(bits(slots), children):
        if support(f.terms) == i:
            continue
        expanded = tuple(substitute(h.terms, {i: f.terms}))
        h = Expression(expanded, -i, f, h)
    return h


def literals(n, shift=0):
    return [atom(1, 2, i+shift) for i in range(n)]


def threshold(children, k):
    return gate(children, truth(len(children), lambda x: x.bit_count() >= k))


def atom(n, t, shift=0):
    return Expression(tuple((b, c << shift) for b, c in logical(n, t)[1]))


def budget(o, fee):
    if o.v == 1:
        require(fee == 1)
    else:
        # 2^fee <= V^9 / 2^6 * (U0*U1/V^2)
        require((1 << (fee+6)) <= o.v**7 * o.u0 * o.u1)


def ordinary():
    by_n = []
    for n in range(6):
        stats = Counter()
        for t in tables(n):
            o = optimum(n, t)
            crosscheck(n, t, o)
            stats["all"] += 1
            if not n or logical(n, t)[0] != (1 << n)-1:
                continue
            h = atom(n, t)
            tree, report = compile_tree(h, o.leaves, Fraction(1, 4))
            require(truth(n, lambda x: predict(tree, x)) == t)
            points = shape(tree)
            require(points["leaves"] >= o.leaves and points["cherries"] >= o.v)
            require(o.rank <= report["used"] <= report["fee"])
            stats["relevant"] += 1
            stats["labels"] += 1 << n
            require(o.rank == report["fee"])
            budget(o, report["fee"])
        by_n.append(dict(n=n, **stats))
    return by_n


def access(n, f, s, eps=Fraction(1, 4), limit=None):
    """Only this private checker has access to the target."""
    seen = set()

    def query(x):
        require(0 <= x < 1 << n and x not in seen)
        seen.add(x)
        return f(x)

    tree, r = learn(n, s, eps, query, limit)
    require(len(seen) == r["queries"]["membership"])
    r["tree"] = shape(tree)
    if n <= 18:
        wrong = sum(f(x) != predict(tree, x) for x in range(1 << n))
        require(wrong <= eps*(1 << n))
        r.update(points=1 << n, wrong=wrong)
    return tree, r


def nested():
    # Interchanging the two endpoints of the hull test would wrongly suggest
    # that this gate is always its first input.
    h = threshold(literals(3), 2)
    g = threshold(literals(3), 2)
    plans = dict(zip((1, 2, 4), (construct(f, 6, Counter())
                                for f in [h]+literals(2, 3))))
    require(enabling(g, plans, 1) is None)
    f = lambda x: (int((x & 7).bit_count() >= 2)+(x >> 3).bit_count()) >= 2
    cost = optimum(5, truth(5, f))
    require(cost.v == 4)
    wrong = sum(f(x) != h.evaluate(x) for x in range(32))
    require(wrong == 8)
    _, report = access(5, f, cost.leaves, limit=2)
    require(report["wrong"] == 0)
    return dict(errors_if_accepted=wrong, optimum=cost._asdict(), learned=report)


def switching():
    # Rank improves if the first block need not be read to completion.
    blocks = [(3, lambda x: bool(x & 3)), (28, lambda x: bool(x & 4) or x & 24 == 24),
              (224, lambda x: bool(x & 32) or x & 192 == 192)]
    outer = lambda x: bool(x & 1) and bool(x & 6)
    f = lambda x: outer(sum(1 << i for i, (_, h) in enumerate(blocks) if h(x)))
    o = optimum(8, truth(8, f))
    costs = [atomic_first(8, f, block) for block in blocks]
    require(o.rank == 2 and min(costs) >= 3)
    children = [threshold(literals(2), 1)]
    for shift in (2, 5):
        children.append(threshold(literals(1, shift)+[threshold(literals(2, shift+1), 2)], 1))
    g = gate(children, truth(3, outer))
    tree, details = compile_tree(g, o.leaves, Fraction(1, 4))
    require(details["fee"] == 2 and all(predict(tree, x) == f(x) for x in range(256)))
    _, report = access(8, f, o.leaves)
    return dict(optimum=o._asdict(), atomic=costs, interleaved=details, learned=report)


def large():
    # The all-zero prefix is the only unfinished one on an OR.
    n = 90
    f = lambda x: bool(x)
    tree, report = access(n, f, n+1, limit=2)
    cut = report["conversion"]["cutoff"]
    require(cut < n and shape(tree)["leaves"] == cut+1)
    require((1 << cut)*Fraction(report["conversion"]["unresolved"]) == 1)
    count = 0
    seen = 0
    while type(tree) is not bool:
        k, tree, yes = tree
        require(yes is True and not k & seen)
        count += 1
        seen |= k
    require(tree is False and count == cut)
    report.update(n=n, wrong=(1 << (n-cut))-1, points=1 << n)
    return report


def audit_selection(t, k, costs, o, stats):
    """Directly inspect all side inputs for each expensive slot."""
    for j in bits((1 << k)-1):
        h = costs[j]
        if h.v == 1:
            continue
        side = ((1 << k)-1) ^ j
        words = tuple(x for x in subs(side) if ((t >> x) ^ (t >> (x | j))) & 1)
        on, off = side, side
        for x in words:
            on &= x
            off &= ~x
        flags = [False, False]
        # Each b flags a hole of color !b in the raw enabling hull.
        for x in subs(side):
            if x in words:
                continue
            wrong = (on & ~x) | (off & x)
            if all(costs[i][3+int(bool(on & i))] > 1 for i in bits(wrong)):
                require(((t >> x) ^ (t >> (x | j))) & 1 == 0)
                flags[1-((t >> x) & 1)] = True
        require(o.v >= h.v and o.u0 >= h.u0 and o.u1 >= h.u1)
        for b, hole in enumerate(flags):
            if hole:
                require(o.v >= h[3+b] and o[3+b] >= 2*h.v)
                stats["holes"] += 1
        if o.v < 2*h.v:
            stats["large"] += 1
            expensive = sum(i for i, c in costs.items() if c.v > 1 and i != j)
            for x in words:
                require(all((x ^ a) in words for a in subs(expensive)))
            if any(flags):
                stats["large_noncube"] += 1
            else:
                stats["large_cube"] += 1


def realizations(pattern):
    """Input blocks are in disjoint consecutive positions."""
    names = [(1, 2), (2, 8), (2, 14), (3, 0xe0), (3, 0xf8), (3, 0xe8),
             (4, 0xfac0), (4, 0xf888)]
    costs = {}
    children = []
    slots = {}
    width = 0
    for p, code in enumerate(pattern):
        m, t = names[code]
        costs[1 << p] = optimum(m, t)
        children.append(atom(m, t, width))
        slots[1 << p] = (m, t, width)
        width += m

    def raw(x):
        return sum(j for j, (m, t, off) in slots.items() if t >> ((x >> off) & ((1 << m)-1)) & 1)
    return width, children, costs, tuple(raw(x) for x in range(1 << width))


def patterns(k):
    widths = (1, 2, 2, 3, 3, 3, 4, 4)
    for p in product(range(8), repeat=k):
        total = sum(widths[a] for a in p)
        if total > 8 or total == k:
            continue
        if k == 4 and p[0] == 0:
            # At four ports use patterns with a nontrivial first block.
            continue
        yield p


def suite():
    stats = Counter()
    samples = {}
    for k in range(2, 5):
        gates = [t for t in tables(k) if logical(k, t)[0] == (1 << k)-1]
        for p in patterns(k):
            n, children, costs, projection = realizations(p)
            for t in gates:
                tab = sum(((t >> x) & 1) << i for i, x in enumerate(projection))
                o = optimum(n, tab)
                g = gate(children, t)
                audit_selection(t, k, costs, o, stats)
                log = Counter()
                a = construct(g, n, log)
                tree, worst, lost = expand(a, n)
                require(not lost and o.rank <= worst <= a.fee)
                require(truth(n, lambda x: predict(tree, x)) == tab)
                budget(o, a.fee)
                stats["labels"] += 1 << n
                stats[a.mode] += 1
                samples.setdefault(a.mode, [list(p), hex(t), n, a.fee])
                stats["cases"] += 1
    require(stats["cases"] == 31584)
    return dict(counts=dict(stats), examples=samples)


if __name__ == "__main__":
    print(json.dumps(dict(raw=ordinary(), nested=nested(), switches=switching(),
                          cutoff=large(), compositions=suite()),
                     sort_keys=True, indent=2))
