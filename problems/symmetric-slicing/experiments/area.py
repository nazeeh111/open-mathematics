"""Certified one-dimensional normal integrals for the two channel comparisons.
All endpoints are integers in units of 10^-180. No special-function library.
The analytic strip and truncation bounds are proved in audit/noise.md.
"""
from math import isqrt

D = 10**180

class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = (D*lo, D*lo) if hi is None else (lo,hi)
        assert self.lo<=self.hi
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __add__(self,y):
        y=iv(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __mul__(self,y):
        if isinstance(y,int):
            u,v=self.lo*y,self.hi*y
            return I(min(u,v),max(u,v))
        v=(self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi)
        return I(min(v)//D,-(-max(v)//D))
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,int):
            assert y>0
            return I(self.lo//y,-(-self.hi//y))
        assert y.lo>0
        a,b=self.lo*D,self.hi*D
        return I(min(a//y.lo,a//y.hi),max(-(-b//y.lo),-(-b//y.hi)))
    def __rtruediv__(self,y): return iv(y)/self
    def sqrt(self):
        return I(isqrt(D*self.lo),isqrt(D*self.hi)+1)
    def within(self,a,b):
        return a*D < self.lo*10**9 and self.hi*10**9 < b*D
    def show(self):
        return (self.lo*10**9//D,-(-self.hi*10**9//D))

def iv(x): return I(x) if isinstance(x,int) else x

def atan_inv(n):
    x=I(1)/n
    v=x
    s=I(0)
    for k in range(70):
        s+=v/(2*k+1)
        v=-v/(n*n)
    return s+I(0,v.hi)

pi=16*atan_inv(5)-4*atan_inv(239)
root=(2*pi).sqrt()

def exp(x):
    if x.hi<0: return 1/exp(-x)
    if x.lo<0:
        return I(exp(I(x.lo,x.lo)).lo,exp(I(x.hi,x.hi)).hi)
    n=1
    while x.hi>n*D: n*=2
    x=x/n
    a=s=I(1)
    for i in range(1,49):
        a=a*x/i
        s+=a
    s+=I(0,(2*a/49).hi)
    while n>1:
        s=s*s
        n//=2
    return s

def nearlog(x):
    z=(x-1)/(x+1)
    assert 2*max(-z.lo,z.hi)<=D
    p=z
    a=I(0)
    for k in range(55):
        a+=p/(2*k+1)
        p=p*z*z
    eps=3*max(-p.lo,p.hi)
    return 2*a+I(-eps,eps)

log2=nearlog(I(2))
def log(x):
    assert x.lo>0
    k=x.lo.bit_length()-D.bit_length()
    return k*log2+nearlog(x/(1<<k) if k>=0 else x*(1<<(-k)))

def mills(x):
    # Integral exp(-v*v/2-x*v) on the positive half-line.
    if x.lo>=2*D:
        a=I(0,91*D)
        for i in range(180,0,-1):
            a=i/(x+a)
        return 1/(x+a)
    if x.hi<=-2*D:
        return root*exp(x*x/2)-mills(-x)
    assert min(x.lo,-x.hi)>=-3*D
    h=x*x/2
    a=x
    total=I(0)
    for j in range(80):
        total+=a/(2*j+1)
        a=-a*h/(j+1)
    eps=max(-a.lo,a.hi)
    return exp(h)*(root/2-total+I(-eps,eps))

def laplace(b,x,t):
    u,v=t/b-x,t/b+x
    a,c=mills(u),mills(v)
    return (a+c)/(2*b),1-(2-u*a-v*c)/(b*(a+c))

def cube(a,x):
    return (exp(a*x-a*a/2)*mills(x-a)-
            exp(-a*x-a*a/2)*mills(x+a))/(2*a)

def evaluate(a,t):
    b=a/I(6).sqrt()
    H,B,G=I(0),I(0),I(0)
    for k in range(145):
        x=I(k)/6
        p=exp(-x*x/2)*(1 if k==0 else 2)/(root*6)
        q=cube(a,x)
        r,g=laplace(b,x,t)
        l=laplace(b,x,I(1))[0]
        H+=p*(q*log(q)-l*log(l))
        B+=p*(log(q)-log(r))
        G+=p*g
    eps=I(-10**170,10**170)
    return H+eps,1-t+B+eps,G+eps

def main():
    assert pi.lo*100>314*D
    first=evaluate(I(1),I(933233)/10**6)
    second=evaluate(I(6)/5,I(8832505)/10**7)
    print('Outward endpoints in units of 10^-9, including quadrature error')
    for label,(h,b,g) in [('1/3',first),('12/25',second)]:
        print(label,'matched',h.show(),'center trial',b.show(),'slope',g.show())
    assert first[0].within(-490000,-460000)
    assert second[0].within(-1130000,-1100000)
    assert first[1].within(46190,46210)
    assert second[1].within(39540,39570)
    assert second[2].within(0,10)
    print('both gaps strictly decrease between the selected powers')

if __name__=='__main__':
    main()
