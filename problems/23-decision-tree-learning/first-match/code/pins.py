"""Finite checks of the single-path bound. Uses exact rational arithmetic.

The public tests in the tiny example are constructed directly, independently
of the text's application to Wang's asymptotic construction.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from functools import lru_cache
import json


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def event(n, predicate):
    return sum(1 << t for t in range(1 << n) if predicate(t))


@lru_cache(None)
def probability(n, num, den, mask):
    weights = [num**i*(den-num)**(n-i) for i in range(n+1)]
    return F(sum(weights[t.bit_count()] for t in members(mask)), den**n)


def lower_sets(n):
    """Enumerate sets closed under dropping a single coordinate."""
    for mask in range(1 << (1 << n)):
        if all(mask >> (t ^ (1 << j)) & 1 for t in members(mask) for j in members(t)):
            yield mask


def harris():
    pairs = singles = 0
    for n in range(5):
        ideal = list(lower_sets(n))
        assert len(ideal) == (2, 3, 6, 20, 168)[n]
        for j in (1, 2, 3, 6):
            assert (1-F(1, 2*j))**j >= F(1, 2)
            def ev(m):
                return probability(n, 1, 2*j, m)
            for a in ideal:
                singles += 1
                assert ev(a)**j >= F(a.bit_count(), 1 << n)
                for b in ideal:
                    pairs += 1
                    assert ev(a & b) >= ev(a)*ev(b)
    # Dropping monotonicity invalidates the step already on one bit.
    assert probability(1, 1, 4, 2)**2 < F(1, 2)
    assert probability(1, 1, 2, 1 & 2) < F(1, 4)
    return dict(thinning=singles, association=pairs)


def threshold(d, delta):
    l = d
    while sum(comb(l, i) for i in range(d))*delta.denominator > (1 << l)*delta.numerator:
        l += 1
    return l, comb(l, d)


def report(q, Q, extra, noisy):
    # Keywords in the theorem: L=1, rows i, singleton C={x[i]}.
    n, d = q*Q + extra, q
    total = (1 << n)-1
    mass = 1 << n
    code = list(product(range(Q), repeat=q))
    pin = {x: sum(1 << (i*Q+c) for i, c in enumerate(x)) for x in code}
    checks = 0
    raw = {}
    alpha, beta = F(1), F(0)

    def conditional(x, mask):
        return F(sum(1 for t in members(mask) if t & pin[x] == pin[x]), 1 << (n-d))

    # A test is positive if no marker outside the banned values occurs
    # on its row. With noise add the single all-matching input.
    for i in range(q):
        for a in range(Q):
            elsewhere = sum(1 << (i*Q+b) for b in range(Q) if b != a)
            m = event(n, lambda t: not t & elsewhere or (noisy and t == total))
            raw[i, a] = m
            for y in code:
                checks += 1
                prob = conditional(y, m)
                if y[i] == a:
                    alpha = min(alpha, prob)
                else:
                    beta = max(beta, prob)
    assert beta == (F(1, 1 << (n-d)) if noisy else F(0))
    delta = F(1, 16)
    l, budget = threshold(d, delta)
    a = alpha-delta-budget*beta if noisy else alpha
    assert 0 < a <= F(1, 1 << (Q-1))
    accepted = {}
    for x in code:
        passed = mass_mask = (1 << mass)-1
        for i in range(q):
            comp = [y for y in code if y[i] != x[i]]
            masks = {y: event(n, lambda t: (pin[x] | t) & pin[y] == pin[y]) for y in comp}
            union = 0
            gains = []
            for y in comp:
                gains.append((masks[y] & ~union, y))
                union |= masks[y]
            gains.append((mass_mask ^ union, None))
            keep = 0
            for _, y in sorted(gains, reverse=True, key=lambda p: p[0].bit_count())[:budget]:
                if y is not None:
                    keep |= masks[y]
            assert keep & ~union == 0
            assert F((union ^ keep).bit_count(), mass) <= delta
            good = mass_mask ^ union
            assert F(good.bit_count(), mass) >= a
            selected = event(n, lambda t: raw[i, x[i]] >> (t | pin[x]) & 1)
            assert F((selected & keep).bit_count(), mass) <= budget*beta
            if not noisy:
                assert selected == good
            passed &= good
        accepted[x] = passed & event(n, lambda t: pin[x] & t == pin[x])
    assert max(sum(mask >> t & 1 for mask in accepted.values()) for t in range(mass)) == 1
    # This construction has only the one-hot word on its public coordinates.
    assert all(mask.bit_count() == (1 << extra) for mask in accepted.values())
    for j in (1, 2, 5):
        p = F(1, 2*j)
        probs = [probability(n, 1, 2*j, mask) for mask in accepted.values()]
        assert all(t**j >= (p**d)**j*a**q for t in probs)
        assert sum(probs) <= 1
        assert len(code)**j * (p**d)**j * a**q <= 1
    return dict(rows=q, alphabet=Q, n=n, assignments=len(code),
                pins_checked=checks, exact=not noisy, alpha=str(alpha), beta=str(beta),
                list_size=1, term_budget=budget, l=l, lower=str(a))


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Unequal pin lengths really require the conditional loss.
    assert F(1, 8)*8 == 1
    m = event(4, lambda t: t & 7 == 7)
    assert F(m.bit_count(), 16) == F(1, 8)
    assert all(m >> t & 1 for t in range(16) if t & 7 == 7)
    return dict(checks=harris(), examples=[
        report(2, 2, 0, False), report(2, 3, 0, False),
        report(3, 2, 0, False), report(2, 2, 7, True)])


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
