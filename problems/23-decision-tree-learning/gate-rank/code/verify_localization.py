"""Exact numerical stress tests for the localization lemma.

Each of two groups has 16*d*M bits of weight 1/(32*d), all initially 0.
Count pairs cover every input orbit, including words in the far region.
Multiplicities are restored when counting represented words.
"""
from fractions import Fraction as Q
from math import comb

from trees import demand
from verify_pair_votes import emit


def kernel(m, u):
    if not u:
        return Q(1)
    x = 1-2*u
    a, b = 1, x
    for _ in range(1, m):
        a, b = b, 2*x*b-a
    return (1-b)/(2*m*m*u)


def stress(root, d):
    m = 3*root
    budget = root*root
    n = 32*d*budget
    radii = [Q(j, 32*d) for j in range(n+1)]
    F = [kernel(m, t/budget) for t in radii]
    weights = [a**(4*d) for a in F]
    for t, a in zip(radii, F):
        demand(0 <= a <= 1 and 9*t*a <= 1, 'global kernel')
        demand(t > Q(1, 16) or a >= Q(2, 3), 'local kernel')
    half = n//2
    rows = [(i, j) for i in range(half+1) for j in range(half+1)]
    mult = [comb(half, i) for i in range(half+1)]
    demand(sum(mult[i]*mult[j] for i, j in rows) == 1 << n, 'orbit count')
    def test(i, j):
        return 2*((3*i-2*j+1)**d-2*(i+2*j)**d)+1
    A = max(abs(test(i, j)) for i,j in rows if i+j <= 2*d)
    near = A*Q(2, 3)**(4*d)
    best, far, centers = 0, 0, []
    for i, j in rows:
        addr = i+j
        t = radii[addr]
        value = abs(test(i, j))
        damped = value*weights[addr]
        if damped > best:
            best, centers = damped, []
        if damped == best:
            centers.append([i, j])
        if t >= Q(3, 4):
            demand(value <= A*(320*t)**d, 'extrapolation')
            far = max(far, damped)
    demand(best >= near > far, 'near wins')
    demand(all(radii[i+j] < Q(3, 4) and F[i+j] > 0 for i,j in centers), 'center')
    demand(5*(d+4*d*(m-1))**2+(4+32*d)*budget <= 784*d*d*budget, 'new cost')
    emit(n=n, mass=budget, degree=d, polynomial_degree=d+4*d*(m-1), centers=centers,
         orbits=len(rows), near_A=A, zero_radii=F.count(0))


def binary(h):
    n = (1 << h)-1
    words = 0
    for k in range(n+1):
        lo, hi = 0, n+1
        for _ in range(h):
            mid = (lo+hi)//2
            if k >= mid:
                lo = mid
            else:
                hi = mid
        demand(hi == lo+1 and lo == k, 'transcript')
        for k1 in (k-1, k+1):
            if 0 <= k1 <= n:
                demand(lo % 2 != k1 % 2, 'neighbor')
        words += comb(n, k)
    demand(words == 1 << n, 'weight count')
    emit(height=h, min_cost=n, words=words)


if __name__ == '__main__':
    for root in (1, 2, 3):
        for degree in (1, 2, 3):
            stress(root, degree)
    for h in range(1, 9):
        binary(h)
