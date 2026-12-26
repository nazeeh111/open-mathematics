"""Two independent algorithms for a one-subset failure after AND substitution."""
from functools import cache
from json import dumps

from shadow import coefficients, fit, subsets, unions
from trees import bits, demand, predict, summary


SUPPORTS = (23, 25, 26, 28, 37, 38, 43, 44, 52, 56)


def minimize(rows):
    out = []
    for q in sorted(set(rows), key=lambda q: (q.bit_count(), q)):
        if all(u & q != u for u in out):
            out.append(q)
    return tuple(out)


def test(paired):
    n = 12 if paired else 6
    full = (1 << n)-1
    P = minimize((u | (u << 6)) if paired else u for u in SUPPORTS)
    def ask(x):
        return int(any(x & u == u for u in P))
    polynomial = coefficients(range(1 << n), ask)
    family = {m for a, _ in polynomial for m in subsets(a)}
    for m in range(1 << n):
        blocks = m | (m >> 6)
        demand((m in family) == (blocks & 15 != 15 and blocks & 51 != 51), 'maximal sets')
    demand(unions(family, 2) == set(range(1 << n)), 'two covering sets')
    # Enumerate every literal assignment. A key is the canonical list of
    # remaining minimal positive terms, unrelated to the polynomial key.
    restrictions = set()
    eligible = {}
    for m in range(1 << n):
        nxt = sum(i for i in bits(full ^ m) if (m | i) in family)
        for o in subsets(m):
            q = minimize(t & ~m for t in P if not t & (m ^ o))
            restrictions.add(q)
            if m in family:
                eligible[q] = eligible.get(q, 0) | nxt

    @cache
    def best(q, mode):
        if not q or q == (0,):
            return 1
        if mode and q not in eligible:
            return 2 << n
        tests = 0
        for p in q:
            tests |= p
        if mode == 2:
            tests &= eligible[q]
        price = 2 << n
        for i in bits(tests):
            low = tuple(v for v in q if not v & i)
            high = minimize(v & ~i for v in q)
            price = min(price, best(low, mode)+best(high, mode))
        return price

    optimum, one, strict = (best(P, mode) for mode in range(3))
    price = {}
    t = fit(polynomial, family, stats=price)
    demand((t is None) == (one > 1 << n), 'one-subset status')
    demand(strict > 1 << n, 'strict assembly unexpectedly feasible')
    demand((optimum, one if one <= 1 << n else None)
           == ((119, None) if paired else (19, 19)), 'reference optima')
    demand(len(eligible) == price['states'], 'eligible states')
    demand(len(restrictions) == (10550 if paired else 186), 'all residuals')
    demand(sum(best(a, 1) <= 1 << n for a in eligible) == price['feasible'],
           'solvable residuals')
    for k in (1, 2):
        tree = t if k == 1 else fit(polynomial, range(1 << n))
        if tree is not None:
            demand(summary(tree)[0] == optimum, 'nonoptimal expansion')
            demand(all(predict(tree, x) == ask(x) for x in range(1 << n)), 'leaves')
    print(dumps(dict(case='paired' if paired else 'base', n=n,
                     terms=len(polynomial), masks=len(family), residuals=len(restrictions),
                     strict=False, optimum=optimum, one_subset=price), sort_keys=True), flush=True)


if __name__ == '__main__':
    test(False)
    test(True)
