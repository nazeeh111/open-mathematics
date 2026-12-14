"""Rational enclosures of the limiting parameter and the adjacent constant."""
from fractions import Fraction as Q

N = 2**14
S = 10**17
P = 14
A = 3414889*S//10**7
B = 3414891*S//10**7


def ceildiv(x, y):
    return -(-x//y)


def logarithm(u, v):
    """Return bounds in units of 1/S for log(u/v), v <= u <= 2v."""
    if not 0 < v <= u <= 2*v:
        raise ValueError('logarithm range')
    a, b = u-v, u+v
    total = 0
    w, z = a, b
    for j in range(P):
        total += 2*S*w//((2*j+1)*z)
        w *= a*a
        z *= b*b
    tail = ceildiv(2*S*w*b*b, (2*P+1)*z*(b*b-a*a))
    return total, total+P+tail


LOG_TWO = logarithm(2, 1)


def base(i):
    """Bounds on y*(1-log y), y=i/(2N), in units of 1/S."""
    if i == 0:
        return 0, 0
    r = 0
    while i << r < 2*N:
        r += 1
    l, u = logarithm(i << r, 2*N)
    return (i*(S-u+r*LOG_TWO[0])//(2*N),
            ceildiv(i*(S-l+r*LOG_TWO[1]), 2*N))


def check():
    # Midpoints bound the integrals from below. Chords bound them from above.
    low, high, jlow, jhigh = 0, 0, 0, 0
    for i in range(2*N+1):
        l, u = base(i)
        if i % 2:
            low += S**2//(A+u)
            jlow += S**3//(B+u)**2
        else:
            weight = 1 if i in (0, 2*N) else 2
            high += weight*ceildiv(S**2, B+l)
            jhigh += weight*ceildiv(S**3, (A+l)**2)
    if not (10**8*low > (10**8+8)*S*N and 10**8*high < (10**8-8)*2*S*N):
        raise ArithmeticError('integral enclosure')
    jl, ju = Q(jlow, S*N), Q(jhigh, 2*S*N)
    dl = Q(S, S+B)**2/(2*ju)
    du = Q(S, S+A)**2/(2*jl)
    if not Q(243548, 10**6) < dl <= du < Q(243549, 10**6):
        raise ArithmeticError('coefficient enclosure')
    print('Parameter between', Q(A, S), 'and', Q(B, S))
    print('Integral tests', Q(low, S*N), Q(high, 2*S*N))
    print('J between', jl, 'and', ju)
    print('Adjacent coefficient between', dl, 'and', du)


if __name__ == '__main__':
    check()
