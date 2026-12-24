"""Independent small rank calculation using all first queries on truth tuples.

No table of previously obtained rank profiles or identities about changing
terminal rewards is used in the optimizer. Run with python3 -B verify_ranks.py.
"""
from functools import cache
from json import dumps

from compiler import Plan
from modules import Op
from trees import demand, predict, summary


def values(terms, n):
    masks = [sum(1 << (int(d)-1) for d in term) for term in terms.split()]
    return tuple(int(any(x & m == m for m in masks)) for x in range(1 << n))


def star(a, b):
    return a+1 if a == b else max(a, b)


def split(v, i):
    return tuple(tuple(y for x, y in enumerate(v) if x >> i & 1 == b) for b in [0, 1])


def branches(v, p, q, inner=()):
    # With an unopened inner gate its slot is always index zero.
    for i in range((len(v)-1).bit_length()):
        a, b = split(v, i)
        if a == b:
            continue
        rest = inner if i else ()
        low = cost(a, p, q, rest)
        high = cost(b, p, q, rest)
        yield i, (cost(inner, low, high) if inner and i == 0 else star(low, high))


@cache
def cost(v, p, q, inner=()):
    if all(y == v[0] for y in v):
        return (p, q)[v[0]]
    return min(y for _, y in branches(v, p, q, inner))


def triple(v, inner=()):
    return [cost(v, a, b, inner) for a, b in [(0, 0), (1, 0), (0, 1)]]


def table(v):
    return sum(y << x for x, y in enumerate(v))


def probe(name, outer, inner, k, raw_expected, permitted_expected):
    n = 5 + k-1
    g = values(outer, k)
    h = values(inner, 5)
    f = tuple(g[2*(x >> 5) + h[x & 31]] for x in range(1 << n))
    plain = triple(f)
    controlled = triple(g, h)
    demand(triple(h) == [2, 3, 3], 'inner profile')
    demand(plain == raw_expected and controlled == permitted_expected, 'composed profile')
    first = dict(branches(f, 0, 0))
    slots = tuple(1 << j for j in range(n))
    root = Op((Op(slots[:5], table(h)), *slots[5:]), table(g))
    plan = Plan(root, n, n)
    tree = plan.write()
    demand(all(predict(tree, x) == y for x, y in enumerate(f)), 'permitted evaluation')
    demand(plan.rank == controlled[0], 'compiler versus independent recurrence')
    out = dict(case=name, inner=triple(h), ordinary=plain, permitted=controlled,
               root_costs=[first[i] for i in range(n)], tree=summary(tree))
    if name == 'eight':
        # A sequential witness for ordinary V1, the exact permitted V1 for m>=2.
        # The two-gate rule at m=1 is retained too.
        u = t = 1
        for m in range(1, 13):
            u = cost(f, 0, u)
            t = cost(g, 0, t, h)
            demand((u, t) == (1 + 2*m, 1 + 3*m), 'serial cost')
        out.update(checked_copies=m, serial_V1=[u, t])
    print(dumps(out, sort_keys=True), flush=True)


if __name__ == '__main__':
    probe('nine', '123 124 134 15 245', '134 234 125 35 45', 5, [3, 4, 4], [4, 4, 4])
    probe('eight', '1 23 34', '123 124 134 235 345', 4, [3, 4, 3], [3, 4, 4])
