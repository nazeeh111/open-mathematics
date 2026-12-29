"""Read a certificate of the optimal pointing radius. No optimization libraries.

Use exact rational matrices at the requested score and risk thresholds.
Each search direction has a label for its quadratic cone and an orientation.
The proof shows the best possible chord radius for the fixed input sensors.
"""
import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from cap import forms, form, matvec, invert, positive, total, verify_multiplier
from verify import dot, read, require, vector


def ratio(term):
    require(type(term) is list and len(term) == 2 and
            all(type(t) is int for t in term) and term[1] > 0, 'expected a rational pair')
    return F(*term)


def verify_aim(data):
    require(type(data) is dict and data.get('format') == 'bw-aim-v1', 'aim certificate')
    rows, center = data['fixed'], data['added']
    require(type(rows) is list and rows and type(rows[0]) is list, 'fixed rows')
    n, d = len(rows), len(rows[0])
    require(n == 2*d-2 and d >= 2, 'use the minimum phase retrieval count')
    vector(center, d)
    level, risk, lo, hi = map(lambda k: ratio(data[k]), ('level', 'risk', 'lo', 'hi'))
    require(0 < lo < hi and hi*hi < 2, 'invalid radius interval')
    # All d-blocks that omit the new row must pass too.
    from itertools import combinations
    from verify import pivot_test
    for subset in combinations(rows, d):
        require(pivot_test(subset, level.numerator, level.denominator), 'fixed score too small')
    tests = list(forms(rows, level, risk))
    require(type(data['multipliers']) is list and len(data['multipliers']) == len(tests),
            'one multiplier per condition')
    dual = []
    for (_, Q), p in zip(tests, data['multipliers'], strict=True):
        verify_multiplier(Q, center, lo, ratio(p))
        # The center selects one of two signs. Check inertia on the
        # hyperplane perpendicular to Q times the center.
        w = matvec(Q, center)
        u = dot(w, center)
        require(u > 0, 'center not strictly inside')
        rank_one = [[a*b for b in w] for a in w]
        require(positive(total((2/u, rank_one), (-1, Q))), 'need one positive eigenvalue')
        dual.append(invert(Q))

    # A center achieving the upper endpoint would pair with each signed
    # vector by at least sine times the length of the vector.
    sine2 = hi**2*(1-hi**2/4)
    def label(i):
        return type(i) is int and 0 <= i < len(tests)
    def leaf(terms, signs):
        require(type(terms) is list and terms, 'empty leaf')
        length = 0
        acc = [0]*d
        for line in terms:
            require(type(line) is list and len(line) == d+1, 'test format')
            j, *v = line
            require(label(j) and j in signs, 'missing sign')
            vector(v, d)
            require(signs[j]*dot(center, v) > 0, 'incorrect orientation')
            require(form(dual[j], v) >= 0, 'not a supporting vector')
            length += isqrt(dot(v, v))
            acc = [a+b for a, b in zip(acc, v, strict=True)]
        require(dot(acc, acc) < length**2*sine2, 'insufficient cancellation')

    require(type(data['nodes']) is list, 'nodes')
    pending = [{0: 1}]
    count = 0
    for item in data['nodes']:
        require(pending, 'trailing data')
        setting = pending.pop()
        if type(item) is int:
            require(label(item) and item not in setting, 'invalid split')
            pending += [setting | {item: 1}, setting | {item: -1}]
        else:
            leaf(item, setting)
            count += 1
    require(not pending, 'truncated tree')
    return lo, hi, count


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path)
    lo, hi, count = verify_aim(read(parser.parse_args().file))
    print(f'{lo} <= optimal chord radius < {hi}, {count} terminal cases')
