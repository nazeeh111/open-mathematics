"""Exhaustive checks of the matroid-gate comparison.

Raw children are thresholds. An exact Bellman recurrence may switch
blocks at every single raw bit. A second recurrence maximizes the fee
over all relevant next logical slots and both possible answers.
"""
from collections import Counter
from functools import cache
from itertools import product
from json import dumps

from trees import bits, demand
from verify_lookahead import tables
from verify_matroid import valid


def submasks(x):
    y = x
    while True:
        yield y
        if y == 0:
            break
        y = (y-1) & x


def maximal(independent):
    return [x for x in independent if not any(x != y and x & y == x for y in independent)]


def test_gate(n, table):
    full = (1 << n)-1
    g = lambda x: table >> x & 1
    ind = [x for x in range(full+1) if not g(x)]
    if not valid(ind):
        return
    bases = maximal(ind)
    if not bases or any(all(i & x for x in bases) for i in bits(full)):
        return
    out = Counter()
    out['gates'] = 1

    @cache
    def cherries(vector):
        # For each block, r raw bits remain and a more ones are needed.
        # Use (0,0) and (0,1) for determined one and zero respectively.
        lo = sum(1 << j for j, (r, a) in enumerate(vector) if a == 0)
        hi = sum(1 << j for j, (r, a) in enumerate(vector) if a <= r)
        if g(lo) == g(hi):
            return 0
        best = None
        for j, (r, a) in enumerate(vector):
            if not r:
                continue
            pair = []
            for bit in (0, 1):
                k = a-bit
                trial = (0, 0) if k == 0 else (0, 1) if k >= r else (r-1, k)
                pair.append(cherries(vector[:j]+(trial,)+vector[j+1:]))
            cost = max(1, sum(pair))
            best = cost if best is None else min(cost, best)
        demand(best is not None, 'live node without a bit')
        return best

    @cache
    def usable(lo, free):
        return tuple(i for i in bits(free)
                     if any(g(lo | x) != g(lo | x | i) for x in submasks(free ^ i)))

    @cache
    def worst(base, bad, heavy, lo, free):
        candidates = [0]
        for i in usable(lo, free):
            for b in (0, 1):
                add = int(not i & heavy and (bool(i & bad) or bool(i & base) != b))
                candidates.append(add + worst(base, bad, heavy, lo | (b*i), free ^ i))
        return max(candidates)

    for vector in product(((1, 1), (2, 1), (2, 2), (3, 2)), repeat=n):
        v = cherries(vector)
        # The only heavy option is majority of three, with two cherries.
        heavy = sum(1 << j for j, p in enumerate(vector) if p == (3, 2))
        e = heavy.bit_count()
        C = full ^ heavy
        P = 1 << e
        demand(P <= v, 'an expensive factor lost')
        k = (v//P).bit_length()-1
        choices = maximal([x for x in ind if not x & heavy])
        bad0 = sum(1 << j for j, p in enumerate(vector) if p == (2, 2))
        bad1 = sum(1 << j for j, p in enumerate(vector) if p == (2, 1))
        out['assignments'] += 1
        out['tight_with_heavy'] += int(e and P == v)
        for A in choices:
            d = max((A & ~B).bit_count() for B in choices)
            B = next(B for B in choices if (A & ~B).bit_count() == d)
            choicesAB = [X for X in choices if not A & B & ~X and not X & ~(A | B)]
            demand({X & A & ~B for X in choicesAB} == set(submasks(A & ~B)),
                   'not all differences occur')
            demand((1 << d)*P <= (2*d+e+1)*v and d <= 2*k+e+5, 'distance')
            demand(all(((X ^ A) & C).bit_count() <= 2*d+e for X in bases), 'projection')
            bad = (bad0 & ~A) | (bad1 & A)
            b = bad.bit_count()
            least = min((bad & ~(A ^ X)).bit_count() for X in bases)
            demand((1 << least)*P <= 2*v and b <= k+1+2*d+e, 'forced replies')
            t = worst(A, bad, heavy, 0, full)
            demand(t <= b+2*d+e+1 <= 9*k+6*e+22, 'unpaid prediction')
            out['references'] += 1
            out['max_d'] = max(out['max_d'], d)
            out['max_t'] = max(out['max_t'], t)
    return out


if __name__ == '__main__':
    for n in range(1, 5):
        total = Counter()
        for t in tables(n):
            result = test_gate(n, t)
            if result:
                for key, value in result.items():
                    if key.startswith('max_'):
                        total[key] = max(total[key], value)
                    else:
                        total[key] += value
        print(dumps(dict(total, slots=n), sort_keys=True), flush=True)
