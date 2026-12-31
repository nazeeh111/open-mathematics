"""Positive Bernstein coefficients on rectangles for the low-dimensional theorem.
All certificates and all endpoint comparisons use exact rational arithmetic.
"""
from math import comb
from fractions import Fraction as Q

# Dimension, A, C, endpoints of lambda, endpoints of w. Units 10^(-3).
ROWS = [
    (2, 1155, 1046, 59, 59, 3430, 3430),
    (3, 1291, 1082, -257, 507, 2733, 6465),
    (4, 1415, 1110, -388, 987, 2439, 11737),
    (5, 1528, 1132, -802, 2165, 373, 25156),
]


def bisect_rows(grid):
    """Coefficients on the two halves in the second variable."""
    left, right = [], []
    for col in grid:
        tri = col
        c, d = [tri[0]], [tri[-1]]
        for _ in range(len(tri)-1):
            tri = [(x+y)/2 for x,y in zip(tri,tri[1:])]
            c.append(tri[0])
            d.append(tri[-1])
        left.append(c)
        right.append(d[::-1])
    return left, right


def cover(grid, limit):
    if limit == 0:
        if any(c <= 0 for row in grid for c in row):
            raise ArithmeticError("nonpositive or unresolved patch")
        return 1
    return sum(cover(g, limit-1) for v in bisect_rows(grid)
               for g in bisect_rows(list(zip(*v))))


def check(row):
    d = row[0]
    A,C,l0,l1,w0,w1 = [Q(i,1000) for i in row[1:]]
    # pi lower bound from Machin's identity and alternating series.
    def atan(x,n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    pi = 16*atan(Q(1,5),10)-4*atan(Q(1,239),5)
    if pi <= Q("3.1415926"):
        raise ArithmeticError("pi enclosure")
    omega = {2:pi,3:4*pi/3,4:pi**2/2,5:8*pi**2/15}[d]
    if A*A < Q(d+2,3) or min(w0,w1) < 0:
        raise ArithmeticError("range or multiplier")
    # exp(-d/5000) >= 1 - d/5000
    if not C**d < omega**2 * Q(d+2,12)**d * (1-Q(d,5000)):
        raise ArithmeticError("insufficient entropy margin")
    q = Q(d+2,d)
    L = 6*(d+4)
    # Power coefficients in (u,z), including affine lambda(z), w(z).
    n = d+2
    poly = [[Q(0)]*(n+1) for _ in range(n+1)]
    def add(i,j,c):
        poly[i][j] += c
    def times_affine(i,j,c,a,b):
        slope = (b-a)/(A-1)
        add(i,j,c*(a-slope))
        add(i,j+1,c*slope)
    add(0,0,C*(1-q))
    add(d,d,C*q)
    add(d+2,d+2,-1)
    times_affine(1,1,1,l0,l1)
    times_affine(0,0,-1,l0,l1)
    times_affine(2,2,1+Q(1,L),w0,w1)
    times_affine(1,1,-2,w0,w1)
    times_affine(0,0,1,w0,w1)
    times_affine(4,2,-A*A/L,w0,w1)
    # Degree n Bernstein coefficients of x^i on [lo,hi].
    def basis(lo,hi):
        return [[sum(Q(comb(h,k)*comb(i,k),comb(n,k))*lo**(i-k)*(hi-lo)**k
                 for k in range(min(h,i)+1)) for h in range(n+1)] for i in range(n+1)]
    U = basis(1/A,Q(1))
    Z = basis(Q(1),A)
    nonzero = [(i,j,c) for i,line in enumerate(poly) for j,c in enumerate(line) if c]
    grid = [[sum(c*U[i][h]*Z[j][k] for i,j,c in nonzero) for k in range(n+1)]
            for h in range(n+1)]
    if d==5:
        try:
            cover(grid,2)
        except ArithmeticError:
            pass
        else:
            raise ArithmeticError('unexpected success of coarse-grid control')
    return cover(grid,{2:0,3:0,4:1,5:3}[d])


if __name__ == "__main__":
    for row in ROWS:
        print(f"d={row[0]} verified {check(row)} rectangles")
