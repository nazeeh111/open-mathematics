"""Finite checks of the deferred trials and the monotone selection rule.

These exact small experiments test the argument. The quantitative theorem
in greedy.tex is asymptotic and is proved separately.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from json import dumps

from trees import demand


def emit(**data):
    print(dumps(data, sort_keys=True), flush=True)


def observe(x):
    for i, v in enumerate(x):
        if v == -1:
            yield x[:i]+(0,)+x[i+1:], x[:i]+(1,)+x[i+1:]


@cache
def discrepancy(x):
    """Two 2-bit trials. On opening, replace every started trial by a fresh one."""
    seen = {i//2 for i, b in enumerate(x) if b != -1}
    num = den = 0
    for a in product(*[(0, 1) if b == -1 else (b,) for b in x]):
        ok = [a[2*j] and a[2*j+1] for j in range(2)]
        for extra in product(range(4), repeat=len(seen)):
            raw = any(ok)
            shifted = any(ok[j] for j in range(2) if j not in seen) or 3 in extra
            num += raw != shifted
            den += 1
    return F(num, den)


@cache
def local(x):
    return max([discrepancy(x)] + [(local(a)+local(b))/2 for a, b in observe(x)])


@cache
def joint(x, y):
    # Stopping one arm still permits free optimization of the second.
    values = [discrepancy(x)*local(y), local(x)*discrepancy(y)]
    for a, b in observe(x):
        values.append((joint(a, y)+joint(b, y))/2)
    for a, b in observe(y):
        values.append((joint(x, a)+joint(x, b))/2)
    return max(values)


def interleaving():
    states = list(product((-1, 0, 1), repeat=4))
    for x, y in product(states, repeat=2):
        demand(joint(x, y) == local(x)*local(y), 'interleaved value')
    start = (-1,)*4
    demand(local(start) == F(63, 128), 'local value')
    emit(case='discrepancy', local=str(local(start)), simultaneous=str(joint(start, start)),
         paired_states=len(states)**2)


def activation():
    # Three blocks each of three two-bit trials. The first bit of the first
    # trial in each block is observed. Then choose one label and, after
    # learning it, one further label to maximize their probability of equality.
    def best(probs):
        return max(p*max(q for j, q in enumerate(probs) if j != i) +
                   (1-p)*max(1-q for j, q in enumerate(probs) if j != i)
                   for i, p in enumerate(probs))
    a = b = F()
    for observed in product((0, 1), repeat=3):
        raw = [1-(1-F(x, 2))*F(3, 4)**2 for x in observed]
        a += best(raw)/8
        b += best([1-F(3, 4)**3]*3)/8
    demand(a == F(5141, 8192) and b == F(1049, 2048), 'deferred trial bias')
    emit(case='activation', agreement_raw=str(a), agreement_shifted=str(b))


def cap():
    # At 9 bits per trial overflow can occur with the factor-8 budget.
    n = 18
    lens = []
    for j in range(512):
        first_zero = ~j & (j+1)
        lens.append(min(9, first_zero.bit_length()))
    out = []
    overflow = added = 0
    for x in range(1 << n):
        a, b = x >> 9, x & 511
        long = lens[a]+lens[b] > 16
        success = 511 in (a, b)
        overflow += long
        added += long and not success
        out.append(int(success or long))
    for x, v in enumerate(out):
        if v:
            demand(all(out[x | (1 << i)] for i in range(n)), 'overflow monotonicity')
    demand(added > 0, 'cap never used')
    emit(case='cap', inputs=len(out), overflow=overflow, changed=added, accepted=sum(out))


def windows():
    checks = costs = 0
    for q in (2, 4, 10, 20, 32, 100):
        for weight in range(89*q, 91*q+1):
            low = 1096*q-weight
            high = 1104*q+1-weight
            demand(low >= 1005*q and 2020*q-high+1 >= 1005*q, 'selected thresholds')
            for sign in (0, 1):
                limit = 91*q-weight if sign else weight-89*q
                # Any feasible extremal correction costs at most 2q+1 positions.
                demand(0 <= limit <= 2*q, 'extreme outside interval')
                for changed in range(limit+1):
                    demand(1005*q-changed >= 1003*q, 'surviving fixed positions')
                    for before, after in product((0, 1), repeat=2):
                        delta = (1+after-before) if sign else (-1+after-before)
                        demand(delta >= 0 if sign else delta <= 0, 'score crossing')
                        checks += 1
        for C in (1, 1900*q, (1900*q)**2, (1900*q)**6):
            L, J = 210*q*C, 20*q*C
            # Charge 1% for leakage and allow 1% slack per b.
            demand(99*L-101*(200*q+1)*C > 1, 'initial shortening')
            demand(99*J-101*(2*q+(8*q+1)*C) > 1, 'selected shortening')
            demand(99*J-101*(4*q+1)*C > 1, 'Z shortening')
            demand((1200*q+1)*C+2*L+1+180*q+J <= 1900*q*C, 'width')
            demand(75*q + (2*1003-4)*q + (2*88-4)*q-q > 2240*q, 'activation slack')
            costs += 1
    # Two incomparable 89q-weight extensions of a prefix with 87q ones.
    # Their join still lies in the band but they differ in 4q positions.
    for q in (2, 4, 10):
        fixed = (1 << (87*q))-1
        left = fixed | ((1 << (2*q))-1) << (87*q)
        right = fixed | ((1 << (2*q))-1) << (89*q)
        upper = left | right
        demand((left ^ right).bit_count() == 4*q and
               (upper ^ left).bit_count() == 2*q and upper.bit_count() == 91*q,
               'incomparable completions')
    emit(case='thresholds', order_checks=checks, price_checks=costs,
         incomparable_addresses=3, full_cost_per_q=2248, required_per_q=2240)


if __name__ == '__main__':
    interleaving()
    activation()
    cap()
    windows()
