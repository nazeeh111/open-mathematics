"""Exact positivity certificates from the frequency sets. Run with Python 3."""
from itertools import zip_longest


def add(a, b):
    return [x + y for x, y in zip_longest(a, b, fillvalue=0)]


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def certificate(A, X, Y):
    """Return Y^n (17 + 10 sum T_a(X/Y)) using the Chebyshev recurrence."""
    n = max(A)
    H = [[1], X]
    for _ in range(2, n+1):
        H.append(add(mul(mul([2], X), H[-1]), mul(mul([-1], mul(Y,Y)), H[-2])))
    F = [17]
    for a in range(1, n+1):
        F = mul(Y, F)
        if a in A:
            F = add(F, mul([10], H[a]))
    return F


for A, B, expected in [((1,2,3,4), 2, 32), ((1,2,4,5,6), 4, 4032),
                       ((1,2,4,6,7,8), 8, 22388992)]:
    cells = [certificate(A, [i,i+1], [B,B]) for i in range(-B,B)]
    m = min(min(row) for row in cells)
    where = [(i,b) for i,row in enumerate(cells,-B) for b,x in enumerate(row) if x == m]
    print(f'A={A} F={certificate(A,[0,1],[1])}')
    print(f'B={B}, checked {sum(map(len,cells))} coefficients, min={m} at (i,b)={where}')
    if m != expected or m <= 0 or any(len(row) != max(A)+1 for row in cells):
        raise ValueError('incorrect table or positivity certificate')
