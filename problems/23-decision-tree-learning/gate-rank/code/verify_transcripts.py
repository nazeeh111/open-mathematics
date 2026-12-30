"""Worked example and signed overlapping threshold tests with hidden inputs."""
from fractions import Fraction
from collections import Counter

import pair_votes as pv
from trees import bits, demand, leaves, predict
from verify import minimum
from verify_gates import direct_primes
from verify_pair_votes import check, emit


def example():
    # a,b,c,d,e in increasing mask order.  The three rows force 1.
    table = tuple(int(any(x & p == p for p in (14, 21, 24))) for x in range(32))
    size, _ = minimum(table)
    sides = tuple(tuple(sorted(direct_primes(table, b))) for b in range(2))
    demand(sides == ((9, 12, 18, 20, 24), (14, 21, 24)), 'prime list')
    records = pv.pairs(sides)
    info, errors = check(5, table, size, Fraction(1, 64), True)
    tree = pv.learn(5, size, Fraction(1, 64), table.__getitem__)
    demand(size == 8 and tree.bit == 4 and info['leaves'] == 9 and not errors, 'first split')
    emit(positives=sides[1], negatives=sides[0], records=len(records), optimum=size,
         leaf_paths=sorted(leaves(tree)), **info)
    for i, name in zip(bits(31), 'abcde'):
        costs, scores = [], []
        for b in (0, 1):
            costs.append(minimum(tuple(y for x, y in enumerate(table)
                                       if bool(x & i) == b))[0])
            active = pv.survive(records, i, b)
            scores.append([pv.elementary(pv.counts(active), r) for r in range(1, 6)])
        emit(bit=name, exact_children=costs, orders=scores)
    for r in range(1, 6):
        oracle = pv.Oracle(5, size, table.__getitem__)
        oracle.rows = tuple(list(side) for side in sides)
        stats = Counter()
        out, risk = pv.attempt(oracle, r, 5, stats)
        demand(not risk and all(predict(out, x) == y for x, y in enumerate(table)), 'complete run')
        emit(order=r, complete_leaves=len(list(leaves(out))), root=out.bit)


def signed(m, degree):
    # Three adaptive sign tests. On a middle layer they may distinguish
    # data assignments arbitrarily, since different members are incomparable.
    # A separate group of bits is not presented to the learner as exceptional.
    k = 3
    n = k+m
    mid = m//2

    def label(x):
        z = x >> m
        y = x & ((1 << m)-1)
        s = y.bit_count()
        if s > mid:
            return 1
        if s < mid:
            return 0
        linear = sum((1, -2, 3, -1, 2, -3)[i] for i in range(m) if y >> i & 1)
        cross = 5*int(y & 3 == 3)-4*int(y & 12 == 12)
        sign = linear+(degree-1)*cross > 0
        return int(bool(z & 1) and (z & 6 == 6 or sign))

    table = tuple(map(label, range(1 << n)))
    demand(all(b <= table[x | i] for x, b in enumerate(table)
               for i in bits(len(table)-1)), 'target monotonicity')
    demand(all(any(table[x] != table[x ^ i] for x in range(len(table)))
               for i in bits(len(table)-1)), 'unused bit')
    size, _ = minimum(table)
    for eps in (Fraction(1, 8), Fraction(0)):
        info, err = check(n, table, size, eps)
        emit(n=n, exceptional=k, degree=degree, positive_inputs=sum(table), exact_size=size,
             eps=str(eps), mismatches=err, **info)


if __name__ == '__main__':
    example()
    for m in (4, 5, 6):
        for d in (1, 2):
            signed(m, d)
