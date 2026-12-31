"""Exact arithmetic for scoring after the candidate answer.

The finite example has two switches, each a three-level recursive
majority on 27 bits. Both payloads are 19-bit majorities. This test
illustrates one root comparison. The asymptotic error lower bound
uses larger switches and is proved separately.
"""
from collections import Counter
from math import comb

import incidence
import pair_votes
from trees import demand
from verify_gates import direct_primes
from verify_pair_votes import emit


def majority(n, r):
    """Positive, negative and directional counts of an r-of-n test."""
    demand(1 <= r <= n, 'constant threshold')
    return comb(n, r), comb(n, n+1-r), [comb(n-1, r-1)]*n


def vote(children):
    """Prime product at a majority of three disjoint children."""
    p = z = 0
    counts = []
    for j, (_, _, directions) in enumerate(children):
        a, b, _ = children[(j+1) % 3]
        c, d, _ = children[(j+2) % 3]
        p += a*c
        z += b*d
        # The other two children occur on opposite sides of a pair.
        counts.extend(x*(a*d + b*c) for x in directions)
    return p, z, counts


def ternary(height, answer=None):
    """If present, answer fixes just the first switch position."""
    if height == 1:
        return majority(3, 2) if answer is None else majority(2, 2-answer)
    other = ternary(height-1)
    return vote([ternary(height-1, answer), other, other])


def records(pair, labels):
    """Explicit pairs for the small truth-table checks."""
    c = pair_votes.counts(pair_votes.pairs(pair))
    return len(pair[1]), len(pair[0]), [c[i] for i in labels]


def check_small():
    labels = [1 << i for i in range(9)]

    def inner(x):
        return sum((x >> t & 7).bit_count() >= 2 for t in (0, 3, 6)) >= 2

    vals = tuple(int(inner(x)) for x in range(512))
    pair = tuple(tuple(sorted(direct_primes(vals, b))) for b in (0, 1))
    raw = pair_votes.pairs(pair)
    demand(records(pair, labels) == ternary(2), 'recursive counts')
    tests = pairs = 0
    for i in labels:
        for a in (0, 1):
            child = (incidence.project(pair[0], i*a, i*(1-a)),
                     incidence.project(pair[1], i*(1-a), i*a))
            direct = tuple(int(inner(x | i if a else x & ~i)) for x in range(512))
            demand(all(set(child[b]) == direct_primes(direct, b) for b in (0, 1)), 'cofactor')
            kept = pair_votes.survive(raw, i, a)
            exact = set(pair_votes.pairs(child))
            projected = [(j, q & ~i, p & ~i) for j, q, p in kept
                         if q & ~i in child[0] and p & ~i in child[1]]
            demand(set(projected) == exact and len(projected) == len(exact),
                   'successive minimality and recomputation disagree')
            demand(sorted(records(child, [k for k in labels if k != i])[2]) ==
                   sorted(ternary(2, a)[2]), 'post-score counts')
            tests += 1
            pairs += len(exact)
    emit(test='two levels', words=512, trials=tests, surviving_pairs=pairs)


def counts(switches, majorities):
    """Disjoint selection rule on two switches and two data groups."""
    result = []
    for j in (0, 1):
        _, _, directions = switches[j]
        p, _, data = majorities[j]
        P, Z, _ = switches[1-j]
        _, z, _ = majorities[1-j]
        result.extend(u*(p*Z + p*z + P*z) for u in directions)
        result.extend(v*switches[j][0]*Z for v in data)
    return result


def coefficients(c):
    """Direct multiplication with multiplicity."""
    a = [1]
    for x in c:
        a = [a[0]]+[u+x*v for u, v in zip(a[1:]+[0], a)]
    return a


def independent(c):
    """Newton identities using the multiplicity table of the counts."""
    freq = Counter(c)
    power = [sum(t*x**k for x, t in freq.items()) for k in range(1, len(c)+1)]
    a = [1]
    for k in range(1, len(c)+1):
        q, r = divmod(sum((-1)**j * a[k-1-j]*power[j] for j in range(k)), k)
        demand(r == 0, 'nonintegral Newton coefficient')
        a.append(q)
    return a


def root():
    sw = ternary(3)
    maj = majority(19, 10)
    rows = []
    for switch in (False, True):
        # Transitivity makes these the only two classes of candidate bits.
        alternatives = []
        for bit in (0, 1):
            switches = [sw, sw]
            majorities = [maj, maj]
            if switch:
                switches[0] = ternary(3, bit)
            else:
                majorities[0] = majority(18, 10-bit)
            c = counts(switches, majorities)
            product = coefficients(c)
            demand(len(product) == 92 and product == independent(c),
                   'coefficient comparison')
            alternatives.append(product)
        rows.append(alternatives)
    gaps = []
    for order in range(1, 92):
        low = min(a[order] for a in rows[1])
        high = max(a[order] for a in rows[0])
        demand(low > high > 0, 'both child counts must favor the data test')
        gaps.append((low-high)*10**6//low)
    for order in (1, 2, 46, 90, 91):
        emit(order=order, gap_per_million=gaps[order-1])
    emit(test='root with exact recomputation', switches=54, data=38, orders=91,
         coefficient_checks=4*91, minimum_gap_per_million=min(gaps),
         closest_order=gaps.index(min(gaps))+1)


if __name__ == '__main__':
    check_small()
    root()
