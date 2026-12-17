"""Rational bounds for the sharp three-value loss.
The online recurrence and the independent top-k sum both use integers.
"""
from math import comb, isqrt
from fractions import Fraction as F


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def bellman(n, k, a, b):
    # Weights a,b,a on 0,1,2. Values at time t are scaled by m**t.
    m = 2*a + b
    row = [0]*(k+1)
    scale = 1
    for t in range(1, n+1):
        result = [0]*(k+1)
        for j in range(1, min(t, k)+1):
            hi, lo = row[j], row[j-1]
            require(hi >= lo, 'capacity')
            result[j] = (a*hi + b*max(hi, lo+scale)
                         + a*max(hi, lo+2*scale))
        scale *= m
        if t < k:
            require(result[t] == t*scale, 'full horizon')
            result[t+1:] = [result[t]]*(k-t)
        row = result
    return row[k]


def offline(n, k, a, b):
    # Layer cake at 1 and 2.
    m = 2*a+b
    def missed(p):
        return sum((k-i)*comb(n, i)*p**i*(m-p)**(n-i)
                   for i in range(k))
    return 2*k*m**n - missed(a) - missed(a+b)


def example(r):
    k, n = 2*r*r, 4*r*r
    a, b = 8*r-5, 10
    require(F(a, 2*a+b) == F(1, 2)-F(5, 16*r), 'rank')
    v = bellman(n,k,a,b)
    p = offline(n,k,a,b)
    require(0 < v < p, 'direction')
    loss = F(2*r*(p-v),p)
    print('D, N, k, scaled loss floor at 1e-9:',r,n,k,loss*10**9//1,flush=True)
    return loss


def atan(x, n=32):
    s = sum(F((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(n))
    return s, s + F(1,(2*n+1)*x**(2*n+1))


a,b = atan(5)
d,e = atan(239)
M = 10**32
lo = F(isqrt((M*M/(2*(16*b-4*d)))//1),M)
hi = F(1+isqrt((M*M/(2*(16*a-4*e)))//1),M)
require(F(39,100)<lo<hi<F(2,5),'normalizing constant')


def gaussian(q):
    # Bounds for phi(q) and Phi(q)-1/2, using alternating partial sums.
    require(0 < q < F(7,5), 'Taylor domain')
    term = F(1)
    density = F(0)
    area = F(0)
    for i in range(32):
        density += term
        area += q*term/(2*i+1)
        term *= -q*q/(2*(i+1))
    return lo*density, hi*(density+term), lo*area, hi*(area+q*term/65)


def certify():
    left = F(124685867462460,10**14)
    right = F(124685867462462,10**14)
    q = F(5,4)
    d,e,u,v = gaussian(left)
    require(left*d-v+left**2*(F(1,2)-v)>0, 'lower root')
    derivative = (left*e-u+left**2*(F(1,2)-u))/(2*left**2)
    lower = u/(2*left)-(e-left*(F(1,2)-v))/2
    upper = v/(2*left)-(d-left*(F(1,2)-u))/2 + (right-left)*derivative
    require(132447139880686180250663 < 10**24*lower < 10**24*upper <
            132447139880686180250664, 'maximum')
    d,e,u,v = gaussian(right)
    require(right*e-u+right**2*(F(1,2)-u)<0, 'upper root')
    d,e,u,v = gaussian(q)
    l = u/(2*q)-(e-q*(F(1,2)-v))/2
    h = v/(2*q)-(d-q*(F(1,2)-u))/2
    require(F(13,100)<l<h and h-l<F(1,10**25), 'three-level loss')
    print('Root strictly between 1.24685867462460 and 1.24685867462462')
    print('Maximum enclosing integers at 1e-24:',lower*10**24//1,-((-upper*10**24)//1))
    # Finite horizon check. Bound P-V from above and P from below
    # separately on [0.185,0.19].
    def prophet(t):
        return 2+4*t-8*t**3+4*t**4
    def online(t):
        return 2+3*t-t**2
    def gap(t):
        return t+t**2-8*t**3+4*t**4
    m = F(1,4)
    require(2*(prophet(m)-online(m))/prophet(m) == F(26,185),'four draws')
    l0,r0 = F(185,1000),F(19,100)
    require(1-24*r0**2>0 and 4-24*r0**2>0, 'increasing')
    require(2*gap(r0)/prophet(l0)<F(131,1000), 'finite inequality')
    print('Four draws: limiting parameter beaten by q=1, scaled loss 26/185')
    print('Limit at 5/4, enclosing integers at 1e-12:',l*10**12//1,-((-h*10**12)//1))


if __name__=='__main__':
    certify()
    for r in [1,2,3,4,6,8,10,12]:
        example(r)
