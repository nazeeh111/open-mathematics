"""Independent checks of the pivotal moment, forced pins and tree sizes."""
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random
import json

from audit import tables
from compare import bits, check, predict
from pivotal import edge_data, filters, fit, isolated, signal, sizes, soft, subsets


def shape(tree):
    todo = [(tree, 0, 0)]
    leaves = Counter()
    nodes = []
    while todo:
        t, mask, word = todo.pop()
        if type(t) is bool:
            leaves[t] += 1
            continue
        i, l, r = t
        bit = 1 << i
        check(not bit & mask)
        nodes.append((bit, mask, word))
        todo.extend(((l, mask | bit, word), (r, mask | bit, word | bit)))
    return leaves, nodes


def compare_counts(n, ys, leaves):
    """Direct definitions of the two crossed labels and the edge boundary."""
    v = (1 << n)-1
    m = len(ys)
    moment = 0
    tight = 0
    for j in bits(v):
        edges = {x for x in range(m) if not x & j and not ys[x] and ys[x | j]}
        if not edges:
            continue
        d = 0
        for i in bits(v ^ j):
            q = sum(not ys[x | i] and ys[x | j]
                    for x in range(m) if not x & (i | j))
            check(2*q == sum((x ^ i) in edges for x in edges))
            d += q == 0
        upper = min(leaves[False], leaves[True])*m
        check((len(edges) << (d+1)) <= upper)
        tight += (len(edges) << (d+1)) == upper
        for x in edges:
            moment += 1 << sum((x ^ i) not in edges for i in bits(v ^ j))
    cap = leaves[True]*leaves[False]*m
    check(2*moment <= cap)
    return dict(tight=tight, equality=int(cap > 0 and 2*moment == cap))


def best_mask(nodes, node):
    """Minimum number of prefix coordinates separating this occurrence."""
    j, m, x = node
    others = [(x ^ v) & m & u for i, u, v in nodes if i == j and (u, v) != (m, x)]
    return min(s.bit_count() for s in subsets(m) if all(s & v for v in others))


def population(ys):
    return Counter((x, y) for x, y in enumerate(ys))


def validate(ys, tree, s):
    leaves, _ = shape(tree)
    check(leaves.total() <= s)
    bad = sum(predict(tree, x) != y for x, y in enumerate(ys))
    return leaves.total(), bad


def exact(n):
    hits = Counter()
    universe = (1 << n)-1
    full = {(m, z) for m in subsets(universe) for z in subsets(m)}
    eps = Fraction(1, 8)
    for truth in tables(n):
        ys = [bool(truth >> x & 1) for x in range(1 << n)]
        hist = population(ys)
        # An unrestricted fit with no cell constraints.
        lo, hi = 1, len(ys)
        while lo < hi:
            mid = (lo+hi)//2
            loss, _ = fit(n, mid, full, hist)
            if loss:
                lo = mid+1
            else:
                hi = mid
        loss, tree = fit(n, lo, full, hist)
        check(loss == 0 and validate(ys, tree, lo) == (lo, 0))
        leaves, nodes = shape(tree)
        hits.update(compare_counts(n, ys, leaves))
        k = max((best_mask(nodes, v) for v in nodes), default=0)
        data = {j: signal(hist, j) for j in bits(universe)}
        c = filters(n, lo, eps, k, hist.total(), data)
        check(all((m, v) in c for _, m, v in nodes))
        errors, h = fit(n, lo, c, hist)
        check(not errors and validate(ys, h, lo) == (lo, 0))
        hits["isolation_"+str(k)] += 1
        hits["cases"] += 1
        hits["points"] += len(ys)
    return dict(n=n, **hits)


def address():
    r = 4
    row = {x: r+i for i, x in enumerate(x for x in range(1 << r) if x.bit_count() == r//2)}
    s = (1 << r)+comb(r, r//2)
    n = r+len(row)
    eps = Fraction(1, 4)

    def ask(x):
        p = x & ((1 << r)-1)
        return bool(x & (1 << row[p])) if p in row else p.bit_count() > r//2

    ys = list(map(ask, range(1 << n)))
    hist = population(ys)
    mass, data = edge_data(n, Counter(range(1 << n)), ask)
    c = filters(n, s, eps, 0, mass, data)
    prefixes = {(m, v) for m in range(1 << r) for v in subsets(m)
                if ask(v) != ask(v | (((1 << n)-1) ^ m))}
    check(prefixes <= c)
    t, info = isolated(n, s, eps, 0, hist, hist)
    size, err = validate(ys, t, s)
    check(not err)
    return dict(n=n, s=s, k=0, points=len(ys), leaves=size, errors=err,
                needed=len(prefixes), **info)


def queries():
    # Ordinary nonmonotone multiplexer, address bits lowest.
    r = 3
    n = r+(1 << r)
    s = 2 << r
    eps = Fraction(1, 4)
    draws, fresh = 20000, 26000
    rng = Random(21382)
    calls = []

    def f(x):
        return bool(x & (1 << (r + (x & ((1 << r)-1)))))

    def ask(x):
        calls.append(x)
        return f(x)

    words = Counter(rng.getrandbits(n) for _ in range(draws))
    hist = Counter((x, f(x)) for x in (rng.getrandbits(n) for _ in range(fresh)))
    t, info = isolated(n, s, eps, 0, words, hist, ask)
    check(len(calls) == len(words)*(n+1))
    ys = [f(x) for x in range(1 << n)]
    size, err = validate(ys, t, s)
    check(not err)
    return dict(n=n, s=s, k=0, draws=draws, fresh=fresh, calls=len(calls),
                points=len(ys), leaves=size, errors=err, **info)


def weighted():
    n, s = 8, 32
    eps = Fraction(1, 4)
    rng = Random(703)
    weights = [0, 4, 3, 0, 2, 0, 4, 1]

    def f(x):
        return sum(w for i, w in enumerate(weights) if x & (1 << i)) >= 7

    def sample(count):
        return Counter((x, f(x)) for x in (rng.getrandbits(n) for _ in range(count)))

    draws, fresh = 65536, sizes(n, s, eps, False)[1]
    t, info = soft(n, s, eps, 1, 1, sample(draws), sample(fresh))
    ys = [f(x) for x in range(1 << n)]
    size, err = validate(ys, t, s)
    check(not err and not info["aborted"])
    return dict(n=n, s=s, draws=draws, fresh=fresh, points=len(ys),
                leaves=size, errors=err, **info)


if __name__ == "__main__":
    print(json.dumps(dict(exact=[exact(n) for n in range(5)],
                          address=address(), query=queries(), sampled=weighted()),
                     indent=2, sort_keys=True))
