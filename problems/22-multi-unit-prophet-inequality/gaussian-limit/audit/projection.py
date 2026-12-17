"""Check the projected virtual policy and all convex-order knots."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict


def verify(test, message):
    if not test:
        raise ArithmeticError(message)


def check_beta(data):
    # Uniformly pooled rates versus Beta(1,2).
    # E(P-z)_+ = (1-z)^3/3. Between knots of the empirical
    # call, find all possible minima by the stationary equation.
    n = len(data)
    verify(sum(data) == F(n, 3), 'mean')
    knots = sorted(set(data) | {F(0), F(1)})
    verify(knots[0] == 0 and knots[-1] == 1, 'range')
    for x, y in zip(knots, knots[1:]):
        u = F(sum(p > x for p in data), n)
        b = sum((p - 1 for p in data if p > x), F(0)) / n
        for z in [x, y]:
            verify((1-z)**3 / 3 >= b + (1-z)*u, 'knot')
        if (1-y)**2 < u < (1-x)**2:
            verify(b <= 0 and 9*b*b >= 4*u**3, 'stationary point')


def test(a, b, c, d):
    paths = []
    for rate, i, j, k in product([3, 5], range(12), range(12), range(12)):
        rates = (rate, a if i < 6 else b, c if j < 6 else d)
        bits = tuple(int(u < p) for u, p in zip((i, j, k), rates))
        paths.append((bits, [F(p, 12) for p in rates]))
    n = len(paths)
    groups = defaultdict(list)
    expanded = []
    for bits, rates in paths:
        for i, p in enumerate(rates):
            expanded.append(p)
            prev = bits[:i]
            key = prev[:prev.index(1)+1] if 1 in prev else prev
            groups[key].append(p)
    projected = {h: sum(x)/len(x) for h, x in groups.items()}
    pooled = [projected[k] for k in groups for _ in groups[k]]
    check_beta(expanded)
    check_beta(pooled)
    for z in set(pooled+expanded):
        call = lambda data: sum(max(F(0), p-z) for p in data)
        verify(call(pooled) <= call(expanded), 'projection')
    def run(h=()):
        if len(h) == 3:
            return F(0)
        p = projected[h]
        if 1 in h:
            return (3-len(h))*p
        return p*run(h+(1,)) + (1-p)*run(h+(0,))
    cost = F(sum(max(0, sum(bits)-1) for bits, _ in paths), n)
    verify(cost == run(), 'excess')
    print('Virtual k=1 N=3 paths', n, 'rates', (a,b,c,d), 'over 12')
    print('Collapsed tree costs', cost, 'cutoffs by history', sorted(projected.items()))
    return cost


if __name__ == '__main__':
    verify(test(3, 5, 3, 5) > 0, 'nontrivial cost')
    verify(test(5, 3, 5, 3) > 0, 'nontrivial cost')
