"""Exact probability that a four-uniform measurement violates a biased parity."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def solve(rows, rhs):
    a = [[Q(x) for x in row]+[Q(b)] for row,b in zip(rows,rhs)]
    for i in range(len(a)):
        pivot = next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[pivot] = a[pivot],a[i]
        divisor = a[i][i]
        a[i] = [v/divisor for v in a[i]]
        for j in range(len(a)):
            if j != i:
                factor = a[j][i]
                a[j] = [v-factor*w for v,w in zip(a[j],a[i])]
    return [row[-1] for row in a]


def parity_range(m, p):
    degree = min(4,m)
    moments = [comb(m,j)*p**j for j in range(degree+1)]
    vertices = []
    for support in combinations(range(m+1),degree+1):
        matrix = [[comb(k,j) for k in support] for j in range(degree+1)]
        masses = solve(matrix,moments)
        if min(masses) >= 0:
            vertices.append(sum(mass for k,mass in zip(support,masses) if k%2))
    return min(vertices),max(vertices)


if __name__ == '__main__':
    intervals = [parity_range(m, Q(1,3)) for m in range(1,9)]
    assert min(min(lo,1-hi) for lo,hi in intervals) == Q(1,81)
    for p in (Q(1,6), Q(1,3)):
        for m in range(1,9):
            print(p,m,*parity_range(m,p))
