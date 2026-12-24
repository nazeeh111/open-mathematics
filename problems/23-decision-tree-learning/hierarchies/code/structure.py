"""Exact tests of certificate projection on all increasing truth tables."""
from collections import Counter
import json
from blocks import identify
from core import bits, require, subs, support, word


def tables(n):
    if not n:
        yield 0
        yield 1
        return
    small = tuple(tables(n-1))
    for a in small:
        for b in small:
            if not (a & ~b):
                yield a | (b << (1 << (n-1)))


def extremal(mask, f):
    return {(f(x), word(f(x), mask, x)) for x in subs(mask)
            if all(f(x ^ i) != f(x) for i in bits(word(f(x), mask, x)))}


def check(n, table):
    f = lambda x: bool(table & (1 << x))
    universe = (1 << n)-1
    reference = extremal(universe, f)
    expr, ask = identify(n, 1 << n, f)
    require(reference == set(expr.terms))
    require(all(expr.evaluate(x) == f(x) for x in subs(universe)))
    require(ask.events["updates"] <= len(reference))
    for h in expr.walk():
        dom = support(h.terms)
        require(extremal(dom, h.evaluate) == set(h.terms))
        if h.key > 0:
            for x in subs(dom ^ h.key):
                if h.evaluate(x):
                    require(all(h.evaluate((x ^ j) | h.key) for j in bits(x)))
        elif h.key < 0:
            require(support(h.low.terms) & support(h.high.terms) == -h.key)
        else:
            require(dom.bit_count() <= ask.events["cap"])
    return ask.events


def exhaustive(n):
    stats = Counter()
    goals = Counter()
    first = {}
    worst = 0
    for t in tables(n):
        events = check(n, t)
        stats.update(events)
        goals["cases"] += 1
        goals["points"] += 1 << n
        worst = max(worst, events["rounds"])
        for op in ("internal", "external", "moves", "edge", "column", "row", "tables", "rounds",
                   "false_split", "false_selector", "redundant", "lifted", "drops"):
            if events[op] > int(op == "rounds") and op not in first:
                first[op] = hex(t)
    require(goals["cases"] == (2, 3, 6, 20, 168, 7581)[n])
    return dict(n=n, events=dict(stats), examples=first, max_rounds=worst, **goals)


def hidden():
    # Read-once weighted threshold of three nontrivial blocks and two bits.
    def f(x):
        values = [int((x & 7).bit_count() >= 2), int((x & 56) == 56),
                  int(bool(x & 448)), int(bool(x & 512)), int(bool(x & 1024))]
        return sum(a*b for a, b in zip(values, (5, 4, 3, 2, 1))) >= 8

    h, ask = identify(11, 2048, f, limit=2)
    require(type(h) is not bool)
    require(all(f(x) == h.evaluate(x) for x in range(2048)))
    require(ask.events['cap'] == 2)
    return dict(n=11, events=dict(ask.events), checked=2048, gates=sum(
        bool(g.key) for g in h.walk()))


if __name__ == "__main__":
    print(json.dumps(dict(hidden=hidden(), small=[exhaustive(n) for n in range(6)]),
                     sort_keys=True, indent=2))
