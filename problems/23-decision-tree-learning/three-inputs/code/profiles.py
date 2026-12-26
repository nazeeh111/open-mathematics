"""Direct table checks of every three-bit interval and four-bit marking.

No test here uses the plan of the learner to decide which marks or which
rows should pass. All masks and all full assignments in a case are tried.
"""
from collections import Counter
import json
from intervals import Cell, allowed, bits, coefficient, fractional, groups, require
from intervals import subs, support, truth
from laboratory import logical
from structure import tables


def relevant(values, marks):
    return sum(i for i in bits(marks) if any(values[y] != values[y ^ i] for y in values))


def delta(values, subset):
    """Repeated one-step differences, independently of the row formula."""
    d = {k: int(v) for k, v in values.items() if not k & ~subset}
    for i in bits(subset):
        d = {k: d[k | i]-v for k, v in d.items() if not k & i}
    return d[0]


def nonzero(vals):
    require(0 not in vals.values(), "zero coefficient on the full support")


def intervals(n):
    mask = (1 << n)-1
    vals = {}
    for t in tables(n):
        f = {y: (t >> y) & 1 for y in subs(mask)}
        if relevant(f, mask) == mask:
            vals[t] = delta(f, mask)
    nonzero(vals)
    sizes = Counter()
    for a, v in vals.items():
        for b, w in vals.items():
            if v != w or a & ~b:
                continue
            between = [c for c, u in vals.items() if u == v and not (a & ~c or c & ~b)]
            require(set(between) == {a, b})
            sizes[len(between)] += 1
    return dict(arity=n, counts=dict(sizes), full_coefficient=vals)


def profile(n, table, terms, domain, marks, report):
    side = domain ^ marks
    cases = {x: {y: (table >> (x | y)) & 1 for y in subs(marks)} for x in subs(side)}
    essential = {x: relevant(v, marks) for x, v in cases.items()}
    good = max(a.bit_count() for a in essential.values()) <= 3
    require(allowed(terms, marks) == good)
    report["markings"] += 1
    if not good:
        report["rejected"] += 1
        return

    c = Cell(terms, marks)
    require(c.t == essential[side])
    top = cases[side]
    for s in groups(marks):
        require(coefficient(c.top, s) == delta(top, s))
    expected = set()
    for x, f in cases.items():
        if essential[x] != c.t or delta(f, c.t) != delta(top, c.t):
            expected.add(x)
    actual = c.conflicts()
    require(bool(actual) == bool(expected))
    if not expected:
        b = c.switch()
        for x, f in cases.items():
            branch = c.top if b is not None and truth(b, x) else c.bottom
            require(all(truth(branch, y) == bool(v) for y, v in f.items()))
        report["single_switch"] += int(b is not None)
        return

    masks = c.masks()
    certs = {side ^ x for x in cases if cases[x] != top and
             all(cases[x | i] == top for i in bits(side ^ x))}
    require(certs == set(masks))
    for s in groups(marks):
        if s != c.t and not s & ~c.t:
            continue
        changed = {x for x, f in cases.items() if delta(f, s) != delta(top, s)}
        maximal = {x for x in changed if not any(y != x and x & y == x for y in changed)}
        require(maximal == set(actual.get(s, ())))
        report["indices"] += 1
    for x in expected:
        require(any(not (c.t & ~s) and any(x & p == x for p in v)
                    for s, v in actual.items()))
        require(any(not (essential[x] & ~s) and any(x & p == x for p in v)
                    for s, v in actual.items()))
        report["alternatives"] += 1

    for s, points in actual.items():
        price = {i: (n+i) % 3 for i in bits(side)}
        counts, denom = fractional(points, masks, price)
        require(all(sum(w for q, w in counts.items() if not q & x) >= denom for x in points))
        report["covers"] += 1


def verify(n):
    stats = Counter()
    for t in tables(n):
        domain, terms = logical(n, t)
        require(domain == support(terms))
        for marked in subs(domain):
            profile(n, t, terms, domain, marked, stats)
        stats["functions"] += 1
    return dict(n=n, **stats)


def next_case():
    for t in tables(4):
        domain, terms = logical(4, t)
        if domain == 15 and not coefficient(terms, domain):
            return dict(table=t, positive=sorted(c for b, c in terms if b),
                        negative=sorted(c for b, c in terms if not b))
    raise ValueError("missing four-bit boundary")


if __name__ == "__main__":
    try:
        nonzero({17: 0})
    except ValueError as err:
        require(str(err) == "zero coefficient on the full support")
    else:
        raise AssertionError("undetected change of the coefficient")
    print(json.dumps(dict(rejected_zero=True, intervals=[intervals(n) for n in range(1, 4)],
                          stages=[verify(n) for n in range(5)],
                          degree_drop=next_case()), sort_keys=True, indent=2))
