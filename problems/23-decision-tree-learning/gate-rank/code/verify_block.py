"""Discriminating examples for the two objectives using one group per state."""
from fractions import Fraction
from functools import cache
from json import dumps

from faces import Product, learn
from residual import assemble, collect, weight
from shadow import subsets
from trees import bits, demand, predict, summary


def run():
    # A small unguarded example for the local majority argument.
    # Exact scores from the bare OR formula will be tested on all masks.
    w, m = 2, 5
    n = w*m
    full = (1 << n)-1
    groups = tuple(3 << (2*j) for j in range(m))
    words = tuple(range(1 << n))
    def ask(x):
        return int(any(x & g == g for g in groups))
    truth = tuple(map(ask, words))
    @cache
    def table(u, o):
        return tuple(truth[(x & ~u) | o] for x in words)
    @cache
    def co(f, i, b):
        return tuple(f[(x & ~i) | (b*i)] for x in words)
    @cache
    def opt(f):
        if min(f) == max(f):
            return 1
        return min(opt(co(f, i, 0))+opt(co(f, i, 1))
                   for i in bits(full) if co(f, i, 0) != f)
    size = opt(truth)
    demand(size == 63, 'unrestricted optimum')
    tau = Fraction(1, 8)
    masks = {a for g in groups for a in subsets(g)}
    for a in words:
        u = sum(bool(g & a) for g in groups)
        q = Fraction(1) if u == 0 else Fraction(2*3**(m-u), 4**m)
        demand(weight(a, words, ask, False) == q, 'bare score')
        demand((q >= 3*tau/4) == (a in masks), 'collection cutoff')
    pool = collect(n, size, tau, ask, seed=513)
    demand(pool == masks, 'joint masks')

    # Inspect both majority conditions by exact tables on fresh inputs.
    zero, one = (0,)*len(words), (1,)*len(words)
    rows = {table(a, o) for a in masks for o in subsets(a)}
    rows.update([zero, one])
    cofactors = {co(f, i, b) for f in rows if f != zero
                 for i in bits(full) for b in (0, 1)}
    minimum = min(map(sum, cofactors))
    demand(minimum == 592 and minimum*2 > len(words), 'no strict majority')
    candidates = {zero, one}
    for i in bits(full):
        literal = tuple(int(bool(x & i)) for x in words)
        candidates.add(literal)
        candidates.add(tuple(1-v for v in literal))
    def loss(f, h):
        return sum(a != b for a, b in zip(f, h))
    gap = min(loss(f, h)-loss(f, one) for f in rows if f != zero
              for h in candidates if h != one)
    demand(gap == 80, 'loss gap')
    info = {}
    t = assemble(n, size, n, ask, pool, words, stats=info)
    demand(summary(t) == (1, 0) and predict(t, 0) == 1, 'nontrivial minimizer')
    demand(Fraction(info['edge_cost']) == Fraction(3**m, 4**m), 'plan cost')
    rejection = learn(n, size, Fraction(1, 8), ask,
                      sampler=Product([Fraction(1, 2)]*n), tau=tau, seed=101)
    demand(rejection is None, 'incorrect error certificate')
    print(dumps(dict(case='block', n=n, groups=m, width=w, masks=len(masks),
                     checked=len(words), table_entries=len(rows), cofactors=len(cofactors),
                     min_ones=minimum, gap=gap, optimum=size, rejected=True, **info),
                sort_keys=True), flush=True)


if __name__ == '__main__':
    run()
