"""Integer enclosures for the angular and correlation formulas."""
from fractions import Fraction as F
from math import isqrt

D=10**25
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
def nth(x,n):
    assert n in [2,4,8] and x>=0
    y=x*D**(n-1)
    while n>1:y=isqrt(y);n//=2
    return y
class Box:
    def __init__(self,l,h):
        assert type(l) is int and type(h) is int and l<=h
        self.l=l;self.h=h
    def __add__(a,b):
        b=box(b);return Box(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return Box(-a.h,-a.l)
    def __sub__(a,b):return a+-box(b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        b=box(b);v=[x*y for x in (a.l,a.h) for y in (b.l,b.h)]
        return Box(min(v)//D,-((-max(v))//D))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=box(b);assert b.l>0
        return a*Box(D*D//b.h,-((-D*D)//b.l))
    def __pow__(a,n):
        assert type(n) is int and n>=0
        t=box(1)
        for i in range(n):t=t*a
        return t
    def root(a,n=2):return Box(nth(a.l,n),nth(a.h,n)+1)
    def data(a):return [a.l,a.h]
def box(x):
    if isinstance(x,Box):return x
    assert type(x) is int or isinstance(x,F)
    return Box(floor(x*D),ceil(x*D))
def atan_inv(n):
    s=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(24))
    return Box(floor(s*D),ceil((s+F(1,49*n**49))*D))
pi=16*atan_inv(5)-4*atan_inv(239)
def cos(x):
    assert 0<=x.l<=x.h<4*D
    z=q=box(1)
    for j in range(1,23):
        q=-q*x*x/((2*j)*(2*j-1))
        z=z+q
    return z+Box(-ceil(F(4**46,product(46))*D),0)
def product(n):
    a=1
    for i in range(2,n+1):a*=i
    return a
def exponential(x):
    assert 0<x.l<=x.h<2*D
    z=q=box(1)
    for j in range(1,41):
        q=-q*x/j;z=z+q
    return z+Box(-ceil(F(2**41,product(41))*D),0)
def response(sig):
    # Expand the Euler integral into a positive series in d=1-sigma.
    d=1-sig;assert 0<d.l<=d.h<D
    term=d/5;result=box(0)
    for j in range(192):
        result=result+term
        term=term*d*(3*j+4)/(3*j+8)
    return result+Box(0,(term/sig).h)
