"""Check every unit replacement in a spherical cap. Exact rational arithmetic.

For a fixed array and center direction, certify g(x) > level and J(x) < risk
whenever the Euclidean distance to either normalized center is <= radius.
For user-supplied arrays the command also checks the unchanged blocks.
A failed test returns a rigorously checked counterexample if possible.
Boundary cases may remain undecided after the bisection budget.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from verify import dot, pivot_test, read, require, vector


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def total(*terms):
    n = len(terms[0][1])
    return [[sum(c*a[i][j] for c, a in terms) for j in range(n)] for i in range(n)]


def matvec(A, x):
    return [dot(r, x) for r in A]


def form(A, x):
    return dot(x, matvec(A, x))


def frame_gram(rows):
    d = len(rows[0])
    return [[sum(F(r[i]*r[j], dot(r, r)) for r in rows) for j in range(d)]
            for i in range(d)]


def invert(A):
    """Exact Gauss-Jordan. Matrices here always have rational entries."""
    n = len(A)
    a = [[*map(F, r), *e] for r, e in zip(A, eye(n), strict=True)]
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k]), None)
        require(p is not None, 'matrix is singular')
        a[k], a[p] = a[p], a[k]
        a[k] = [z/a[k][k] for z in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                a[i] = [v-a[i][k]*w for v, w in zip(a[i], a[k], strict=True)]
    return [r[n:] for r in a]


def positive(A):
    B = A
    while B:
        if B[0][0] <= 0:
            return False
        B = [[x-r[0]*B[0][j+1]/B[0][0] for j, x in enumerate(r[1:])] for r in B[1:]]
    return True


def integer_ray(y):
    scale = lcm(*(a.denominator for a in y))
    x = [int(a*scale) for a in y]
    g = gcd(*x)
    return [a//g for a in x]


def verify_direction(Q, w, radius, ray):
    """The indicated ray lies in the closed cap and violates strict positivity."""
    vector(ray, len(w))
    c = 1-radius**2/2
    require(dot(w, ray)**2 >= c*c*dot(w, w)*dot(ray, ray), 'outside cap')
    require(form(Q, ray) <= 0, 'no violation')


def verify_multiplier(Q, w, radius, p):
    c = 1-radius**2/2
    I = eye(len(w))
    axis = [[F(i*j, dot(w, w)) for j in w] for i in w]
    require(p >= 0 and positive(total((1, Q), (p, I), (-p/(c*c), axis))),
            'not a positive certificate')


def decide(Q, w, radius, steps=120):
    """Return a checked scalar or an obstruction. No floating point search."""
    require(isinstance(radius, F) and 0 < radius and radius**2 < 2, 'radius')
    vector(w, len(Q))
    if positive(Q):
        return F(0)
    if form(Q, w) <= 0:
        verify_direction(Q, w, radius, w)
        return w
    c = 1-radius**2/2
    I = eye(len(w))
    lo, hi = F(0), None
    for _ in range(steps):
        p = max(2*lo, F(1)) if hi is None else (lo+hi)/2
        S = total((1, Q), (p, I))
        if not positive(S):
            lo = p
            continue
        y = matvec(invert(S), w)
        if p*dot(w, y) < c*c*dot(w, w):
            verify_multiplier(Q, w, radius, p)
            return p
        if form(Q, y) <= 0:
            if dot(w, y)**2 >= c*c*dot(w, w)*dot(y, y):
                ray = integer_ray(y)
                verify_direction(Q, w, radius, ray)
                return ray
            lo = p
        else:
            hi = p
    raise ArithmeticError('undecided at this precision')


def forms(rows, level, risk):
    n, d = len(rows), len(rows[0])
    require(n >= d >= 2 and type(rows) is list, 'dimensions')
    require(isinstance(level, F) and 0 < level < 1 and isinstance(risk, F) and risk > 0,
            'threshold or error coefficient')
    for row in rows:
        vector(row, d)
    I = eye(d)
    M = invert(frame_gram(rows))
    M2 = [matvec(M, r) for r in M]
    q = d*risk-sum(M[i][i] for i in range(d))
    yield 'risk', total((1, M2), (q, I), (q, M))
    for ids in combinations(range(n), d-1):
        block = [rows[i] for i in ids]
        require(pivot_test(block, level.numerator, level.denominator), 'threshold at or above rho')
        L = invert(total((level**2, I), (-1, frame_gram(block))))
        yield ids, total((1, L), (-1, I))


def test_cap(rows, w, radius, level, risk):
    successes = []
    for key, Q in forms(rows, level, risk):
        ans = decide(Q, w, radius)
        if type(ans) is list:
            print('failed at', key, 'with direction', ans)
            return False
        successes.append((key, str(ans)))
    print('all strict tests passed', len(successes), 'multipliers', successes)
    return True


def check_all(rows, w, radius, level, risk):
    """A strict score floor on both old and new blocks."""
    require(isinstance(level, F) and 0 < level < 1, 'score level')
    require(type(rows) is list and rows and type(rows[0]) is list, 'fixed input')
    d = len(rows[0])
    require(len(rows) >= d >= 2, 'dimensions')
    for a in rows:
        vector(a, d)
    for ids in combinations(range(len(rows)), d):
        if not pivot_test([rows[i] for i in ids], level.numerator, level.denominator):
            print('fixed block fails the strict floor', ids)
            return False
    return test_cap(rows, w, radius, level, risk)


def example():
    c = read(Path(__file__).resolve().parent/'certificates'/'random4.json.gz')
    rows, w = c['fixed'], [5, 0, 4, 5]
    require(len(rows) == 6 and len(rows[0]) == 4, 'example shape')
    level, risk = F(5872, 100000), F(2, 3)
    r = F(2359953743, 10**11)
    require(not pivot_test(rows[:4], level.numerator, level.denominator), 'fixed block')
    require(test_cap(rows, w, r, level, risk), 'inner radius')
    key, K = next(forms(rows, level, risk))
    outer = r+F(1, 10**11)
    ray = decide(K, w, outer)
    require(key == 'risk' and type(ray) is list and form(K, ray) < 0, 'outer witness')
    verify_direction(K, w, outer, ray)
    require(dot(w, ray)**2 > (1-outer**2/2)**2*dot(w, w)*dot(ray, ray), 'strictly inside')
    short = [round(F(a*10**14, max(map(abs, ray)))) for a in ray]
    if (form(K, short) < 0 and
            dot(w, short)**2 > (1-outer**2/2)**2*dot(w, w)*dot(short, short)):
        ray = short
    verify_direction(K, w, outer, ray)
    print('risk witness', ray)
    # A rounded center very close to the optimal robust line.
    z = [614796843, -15574578, 485012017, 621727929]
    s = F(5871624613219, 10**14)
    require(not pivot_test(rows[:4], s.numerator, s.denominator), 'old score ceiling')
    require(test_cap(rows, z, F(3393264, 10**8), s, risk), 'near-optimal tolerance')
    print('sharp chord radius between', r, 'and', outer)
    return r, outer


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, nargs='?', help='JSON containing fixed, added')
    parser.add_argument('--level', type=F)
    parser.add_argument('--risk', type=F)
    parser.add_argument('--radius', type=F)
    args = parser.parse_args()
    if args.input is None:
        require(all(t is None for t in [args.level, args.risk, args.radius]), 'provide an array')
        example()
    else:
        p = read(args.input)
        require(args.level and args.risk and args.radius, 'specify level, risk and radius')
        if not check_all(p['fixed'], p['added'], args.radius, args.level, args.risk):
            parser.exit(1)
