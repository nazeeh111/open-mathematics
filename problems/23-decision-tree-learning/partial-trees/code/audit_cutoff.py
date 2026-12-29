"""Deterministic boundary tests using analytic joint masses and flip probabilities."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
import json

import by_rank
import prefix


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def rare_test(k, sign):
    """One high bit OR a conjunction of k low bits is a rank-one list."""
    n = k+1
    cap = by_rank.Limits(n, 1, Q(1, 8))
    high = 1 << k
    tail = high - 1

    def influence(i):
        exact = Q(high-1 if i == high else 1, high)
        return max(0, min(1, exact + sign*cap.tau))

    def joint(mask, ones, label):
        mass = Q(1, 1 << mask.bit_count())
        high_0 = Q(1, 2) if not mask & high else int(not ones & high)
        tail_1 = 0 if mask & tail & ~ones else Q(1, 1 << (tail ^ (tail & mask)).bit_count())
        prob_0 = mass * high_0 * (1-tail_1)
        value = mass - prob_0 if label else prob_0
        return max(0, min(1, value + sign*cap.mass))

    h, info = by_rank.from_table(cap, influence, joint)
    require(h == (high, False, True), 'unexpected approximation', k, sign, info)
    require(Q(1, 1 << (k+1)) <= 7*cap.eps/64)
    return info['retained']


def depth_test(exact_rank, signs):
    """Analytic masses for a decision list with a nonconstant tail.

    Its last three bits compute either a dictator or three-bit majority.
    Both choices are balanced, so the early list has the same label rates.
    """
    preliminary = by_rank.Limits(1, 1, Q(1, 8))
    d = preliminary.depth
    n = d+3
    cap = by_rank.Limits(n, 1, Q(1, 8))
    tail = 7 << d

    def mean(mask, ones):
        prob = Q(0)
        residual = Q(1)
        for j in range(d):
            p = Q(1, 2) if not (mask >> j & 1) else Q(int(ones >> j & 1))
            prob += residual*p*(j % 2)
            residual *= 1-p
        tails = [x for x in range(8) if x & (mask >> d) == ones >> d]
        outcomes = [x & 1 if exact_rank == 1 else int(x.bit_count() >= 2) for x in tails]
        return prob + residual*Q(sum(outcomes), len(outcomes))

    def joint(mask, ones, label):
        v = mean(mask, ones)
        return max(0, min(1, (v if label else 1-v)/(1 << mask.bit_count()) + signs*cap.mass))

    def influence(i):
        # Every list position has one fixed monotone direction.
        diff = abs(mean(i, i)-mean(i, 0))
        return max(0, min(1, diff + signs*cap.tau))

    h, info = by_rank.from_table(cap, influence, joint)
    require(h is not None, info)
    require(info['depth'] == d and info['rank'] == 1 and info['at_limit'] > 0, info)

    def risk(node, mask, ones):
        if type(node) is bool:
            p = mean(mask, ones)
            return 1-p if node else p
        i, left, right = node
        require(not i & mask)
        return (risk(left, mask|i, ones) + risk(right, mask|i, ones|i))/2

    error = risk(h, 0, 0)
    require(error == Q(1, 1 << (d+1)), 'unexpected error', error)
    require(error <= 7*cap.eps/64)
    return dict(exact_rank=exact_rank, noise=signs, depth=d, mismatches=str(error),
                at_limit=info['at_limit'], leaves=info['leaves'])


def split_family():
    """Compute all 26 influences for t=2 via a separation into 11 and 15 bits.

    Enumerate all words on each part, combining counts by majority state.
    This avoids enumerating 67 million full words.
    """
    t, r = 2, 6
    x_size = 2*r-1
    m = comb(2*t, t)
    rest_size = 5+2*t+m
    X = range(1 << x_size)
    Y = range(1 << rest_size)
    z = (1 << r)-1
    middle = [u for u in range(1 << (2*t)) if u.bit_count() == t]
    def state(x):
        return 0 if x.bit_count() < r else 1 if x == z else 2
    def response(y):
        p = int(bool(y & 7))
        w = int(bool(y & 24))
        a = (y >> 5) & ((1 << (2*t))-1)
        s = int(a.bit_count() > t or (a in middle and y >> (5+2*t+middle.index(a)) & 1))
        return 0, p*(w | s), p
    states = [state(x) for x in X]
    labels = [response(y) for y in Y]
    freqs = Counter(states)
    change = {(i, j): sum(v[i] != v[j] for v in labels) for i,j in product(range(3), repeat=2)}
    denom = len(X)*len(Y)
    measured = [Q(sum(change[states[x], states[x ^ (1 << k)]] for x in X), denom)
                for k in range(x_size)]
    for k in range(rest_size):
        count = 0
        for y in Y:
            a, b = labels[y], labels[y ^ (1<<k)]
            count += freqs[1]*(a[1] != b[1]) + freqs[2]*(a[2] != b[2])
        measured.append(Q(count, denom))
    atom = Q(1, 2**x_size)
    e = Q(comb(2*r-2, r-1), 2**(2*r-2))
    p = Q(7, 8)
    predicted = ([p*(e-atom/4)]*r + [p*(e+atom/4)]*(r-1)
                 + [(Q(1, 2)-atom/8)/4]*3 + [p*atom/4]*2
                 + [p*atom*Q(m, 4*2**(2*t))]*(2*t) + [p*atom*Q(1, 4*2**(2*t))]*m)
    require(measured == predicted, measured, predicted)
    return dict(full_words=denom, influences=len(measured),
                classes={str(k):v for k,v in Counter(measured).items()})


if __name__ == '__main__':
    print(json.dumps(dict(rare_retained={k: [rare_test(k,j) for j in (-1,0,1)]
                                         for k in (43,44,45,46,47,800)},
                          cutoff=[depth_test(r,j) for r in (1,2) for j in (-1,0,1)],
                          family=split_family()), indent=2))
