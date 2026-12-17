"""Rational Gaussian hinge enclosures. Every endpoint is directed."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


def require(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


P = 10**124
H = 10**66


def arc(x):
    a = sum(F((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(99))
    return a-F(1,199*x**199),a


l,h = arc(5)
a,b = arc(239)
pi0,pi1 = 16*l-4*b,16*h-4*a
require(3 < pi0 < pi1 < 4 and (pi1-pi0)*P < 1, 'Machin')


def floor(x):
    return F((x*H)//1,H)


def ceil(x):
    return -floor(-x)


def root(x):
    return F(isqrt((x*P*P)//1),P)


@lru_cache(None)
def constant(v):
    return root(v/(2*pi1)), root(v/(2*pi0))+F(1,P)


def series(q,offset):
    """E(q)=exp(q/2) and S(q)=sum q^j/(2j+1)!!, respectively."""
    require(0 <= q <= 196 and offset in (0,1),'series domain')
    x,y = q.numerator,q.denominator
    a=b=lo=hi=P
    for i in range(1,361):
        den=y*(2*i+offset)
        a=(a*x)//den
        b=(b*x+den-1)//den
        lo+=a
        hi+=b
    require(2*x <= den,'tail')
    return F(lo,P),F(hi+b,P)


@lru_cache(None)
def moments(v,t):
    """Density times variance, right tail and call for N(0,v) at t."""
    v,t = F(v),F(t)
    require(v>0 and t>=0,'Gaussian domain')
    q=t*t/v
    A,B=series(q,0)
    c,d=series(q,1)
    g,h=constant(v)
    g,h=g/B,h/A
    lo=F(1,2)-t*h*d/v
    hi=F(1,2)-t*g*c/v
    require(0<lo<=hi<=F(1,2) and 0<g-t*hi,'Gaussian enclosure')
    return floor(g),ceil(h),floor(lo),ceil(hi),floor(g-t*hi),ceil(h-t*lo)
