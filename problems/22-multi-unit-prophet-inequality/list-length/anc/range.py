"""Rational bounds on the intermediate range of n/L for one choice."""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor


@lru_cache(None)
def exponent(x):
    """Bounds for exp(-x) by the two powers in the paper."""
    if not 0 <= x <= 16:
        raise ArithmeticError("exponential argument")
    size, m = 1 << 104, 1 << 32
    p = size - ceil(x * size / m)
    q = ceil(Q(size**2, size + floor(x * size / m)))
    for _ in range(32):
        p = p*p//size
        q = (q*q+size-1)//size
    return Q(p, size), Q(q, size)


def lower(x):
    return exponent(x)[0]


def upper(x):
    return exponent(x)[1]


def check(g, h, d, b, X, A, Y, B):
    """g <= n/L <= h, d <= 1/n <= b."""
    def block(x, a):
        z, w = x*h, x*g
        if z*b >= 1:
            raise ArithmeticError("base")
        lo = w+w*w*d/2
        hi = z+z*z*b/(2*(1-z*b))
        factor = 1+(z*b)**2/(8*(1-z*b)**3) if a else 1
        return upper(lo), lower(hi*a), upper(lo*a)*factor

    if X < Y or Y < 1 or A+B+3*b > 1:
        raise ArithmeticError("trial")
    U = h+h*h*b/(2*(1-h*b))
    T, W = lower(U), upper(g+g*g*d/2)
    x, p, P = block(X, A)
    y, q, R = block(Y, B)
    J = p*q*lower(U*(1-A-B))
    s = (1-p)/X
    t = P*(1-q)/Y
    loss = J-P*R*W-s*x-t*y
    mass = P*R-J+s+t
    if min(loss, mass) <= 0:
        raise ArithmeticError("lower bound")
    trial = loss / mass

    base = 1-(1+g)*upper(g-g*g*b/2)
    if base <= 0 or b*(1+h) >= 1:
        raise ArithmeticError("denominator")
    T0 = (1-g*d-T)/base
    C = h/(1+h*d)-1+upper(h-h*h*b/2)
    c = (1-2*b)/(1+h*b)
    H = T0*h*b/2
    if c < Q(1, 2) or min(C, T0) <= 0:
        raise ArithmeticError("constants")
    # All j with j*n/L >= 8.
    cost = T0*C/g * 8*upper(Q(8)) + H*64*upper(8*c)
    for j in range(1, ceil(8/g)):
        z, w = j*g, j*h
        first = max(0, j*T0*C-1) * upper(z+z*z*d/2)
        cost = max(cost, first + H*w*w*upper(z*c))
    if cost >= trial:
        raise ArithmeticError((g,h,d,b,X,A,Y,B,cost,trial))
    return floor((trial-cost)*10**6)


def run():
    # Endpoints and steps in units of 1/2000. The last column gives the
    # number of equal subintervals of [0, 1/96].
    groups = [(250,400,1,3), (400,800,2,2), (800,1600,4,2),
              (1600,2000,5,2), (2000,2200,4,4),
              (2200,2400,2,7), (2400,3200,2,10)]
    nboxes = 0
    for start, stop, step, parts in groups:
        if (stop-start) % step:
            raise ArithmeticError("gap")
        worst = 10**6
        for i in range(start, stop, step):
            g, h = Q(i, 2000), Q(i+step, 2000)
            if h <= Q(4, 5):
                args = floor(Q(3,2)+4/(g+h)), Q(47,100), 1, 0
            elif h <= Q(6, 5):
                args = 4, Q(23,100), 2, Q(32,100)
            else:
                args = 3, Q(19,100), 2, Q(26,100)
            for j in range(parts):
                d, b = Q(j, 96*parts), Q(j+1, 96*parts)
                worst = min(worst, check(g,h,d,b,*args))
                nboxes += 1
        print(start, stop, step, parts, worst, flush=True)
    print("Rational boxes", nboxes)


if __name__ == "__main__":
    run()
