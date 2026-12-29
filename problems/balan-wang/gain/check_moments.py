"""Check the symmetric sum and the deletion weights in Section 5.

Inputs are literal integer rows. The required powers of all
determinants and conditional means below are rational. In the square-mean case
we cancel square roots symbolically before comparing rational quantities.
These are finite identity checks, with no inference in growing dimension.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path

from check_extrapolation import determinant, minors, require


def mean(values):
    a = list(values)
    return sum(a, Q(0)) / len(a)


def upper_root(x, q):
    """Round the nonnegative q-th root up to the next multiple of 10^-8."""
    if q == 1:
        return x
    scale = 10**8
    a = isqrt(x.numerator * scale**2 // x.denominator)
    return Q(a if a*a*x.denominator == x.numerator*scale**2 else a+1, scale)


def inspect(weights, n, d, q):
    """Check every set of size d-1, every plane, and the transfer on it."""
    require(q in (1, 2), 'use order 1 or 2')
    u = frozenset(range(n))
    completions = n-d+1
    higher, inverse, Tq = {}, {}, {}
    for J0 in combinations(range(n), d-1):
        J = frozenset(J0)
        vals = [weights[J | {i}] for i in u-J]
        higher[J] = mean(t**q for t in vals)  # D_J^q
        inverse[J] = mean(Q(1, t) for t in vals)
        Tq[J] = higher[J] * inverse[J]**q
        require(Tq[J] >= 1, 'mean smaller than harmonic mean')
        # Local deletion: sum over every block B with the same J.
        # Cancelling D_J from T_J^(q+1)/D_J leaves a rational number.
        weighted = mean(Tq[J]/t for t in vals)
        require(weighted == higher[J]*inverse[J]**(q+1), 'deletion weight')

    count, pairs = 0, 0
    for H0 in combinations(range(n), d-2):
        H = frozenset(H0)
        exterior = sorted(u-H)
        p = {i: H | {i} for i in exterior}
        edge = {(i, j): weights[H | {i, j}] for i in exterior for j in exterior if i != j}
        def other(i):
            return [j for j in exterior if j != i]

        # Use reciprocal maximum kernel entries as substitutes for the
        # angular gaps in this finite Jensen check. This gives the same
        # algebra with positive weights. It does not test an angle estimate.
        # A[j] is (w_j max_i L_ij)^q, independent of D_H.
        A = {j: max(higher[p[i]] / (completions*edge[i, j])**q
                    for i in other(j)) for j in exterior}
        left, right, bound = Q(0), Q(0), Q(0)
        for i in exterior:
            # Divide the weighted sums by D_H/(e+2).
            row = other(i)
            S = sum(upper_root(higher[p[i]]/(completions*edge[i, j])**q / A[j], q)
                    for j in row)
            require(0 < S <= completions, 'row bound')
            bound = max(bound, S)
            vals = [Q(1, edge[i, j]) for j in row]
            require(sorted(vals) == sorted(Q(1, weights[p[i] | {l}]) for l in u-p[i]),
                    'extensions')
            require(higher[p[i]]*mean(vals)**q == Tq[p[i]], 'symmetric potential')
            lhs = Tq[p[i]]*inverse[p[i]]
            rhs = mean(A[j]/edge[i, j] for j in row)
            require(lhs <= S**q * rhs, 'row mean inequality')
            left += lhs
            right += rhs
            pairs += len(row)
        reversed_sum = sum(A[j]*inverse[p[j]] for j in exterior)
        require(right == reversed_sum and left <= bound**q*reversed_sum,
                'symmetry or moment inequality')
        count += 1
    require(count == comb(n, d-2) and pairs == count*completions*(completions+1),
            'plane count')
    return Tq, count, pairs


def check(rows):
    require(type(rows) is list and rows and type(rows[0]) is list, 'rows')
    n, d = len(rows), len(rows[0])
    require(2 <= d <= n-2 and all(type(a) is list and len(a) == d and
            all(type(z) is int for z in a) for a in rows), 'integer directions')
    u = frozenset(range(n))
    p = {}
    for labels, v in minors(rows).items():
        raw = abs(determinant([rows[i] for i in labels]))
        require(v and raw == abs(v), 'minor')
        p[frozenset(labels)] = raw

    # Complementary maximal minors agree up to an irrelevant common factor.
    dual = {u-B: v for B, v in p.items()}
    planes = pairs = 0
    data = []
    for q in (1, 2):
        a, c, b = inspect(p, n, d, q)
        x, h, y = inspect(dual, n, n-d, q)
        planes += c+h
        pairs += b+y
        data.append((a, x))

    for B, val in p.items():
        C = u-B
        z = {(i, l): Q(p[(B-{i}) | {l}], val) for i in B for l in C}
        column = {i: [Q(1)]+[z[i, l] for l in C] for i in B}
        row = {l: [Q(1)]+[z[i, l] for i in B] for l in C}
        for q, (X, Y) in enumerate(data, 1):
            def ratio(directions):
                return mean(t**q for t in directions)*mean(1/t for t in directions)**q
            require(all(ratio(column[i]) == X[B-{i}] for i in B), 'column identity')
            require(all(ratio(row[l]) == Y[C-{l}] for l in C), 'dual identity')
        # With d,e >= 2 the estimates in the text allow the numerical
        # coefficient 8*sqrt(2)+4 < 16 in the first moment of c_i/c_k.
        c = [mean(w) for w in column.values()]
        spread = mean(c)*mean(1/t for t in c)
        X, Y = data[1]
        X2 = mean(X[B-{i}] for i in B)
        Y2 = mean(Y[C-{l}] for l in C)
        require((spread-1)**4 <= 16**4*X2*Y2**2, 'ratio comparison')
    return dict(blocks=len(p), planes=planes, terms=pairs)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', type=Path)
    for path in parser.parse_args().inputs:
        print(path.name, check(json.loads(path.read_bytes())['rows']), flush=True)
