"""Independent stopped-moment test for all small quotas.

Evaluate the two finite sums directly through N=127. On the tail use
the expansion in powers of z-1 in *both* cases, with signed intervals.
"""
from math import isqrt, comb, factorial
if not __debug__:raise SystemExit("enable assertions")

U=1<<74
def up(x,d):return -(-x//d)
class I:
    __slots__=("l","h")
    def __init__(self,x,y=None):
        if y is None:
            assert isinstance(x,int)
            self.l=self.h=x*U
        else:
            assert x<=y
            self.l,self.h=x,y
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,x):
        a=asI(x)
        return I(self.l+a.l,self.h+a.h)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return x+(-self)
    def __mul__(self,x):
        a=asI(x)
        b=(self.l*a.l,self.l*a.h,self.h*a.l,self.h*a.h)
        return I(min(b)//U,up(max(b),U))
    __rmul__=__mul__
    def __truediv__(self,x):
        a=asI(x)
        assert a.l>0
        return I(self.l*U//(a.h if self.l>=0 else a.l),up(self.h*U,a.l if self.h>=0 else a.h))
    def __rtruediv__(self,x):return asI(x)/self
    def __pow__(self,n):
        if n==0:return I(1)
        if n==1:return self
        half=self**(n//2)
        v=half*half
        return v*self if n%2 else v
    def sqrt(self):
        return I(isqrt(self.l*U),isqrt(self.h*U)+1)
def asI(x):return x if isinstance(x,I) else I(x)
def rel(v):
    # (exp(v)-1)/v with a two-sided enclosure for the positive remainder.
    assert 0<=v.l and v.h<=U
    t=I(U,2*U)
    for i in range(23,1,-1):t=1+v*t/i
    return t
def discount(v):
    assert v.l>=0 and v.h<=16*U
    return 1/(1+(v/16)*rel(v/16))**16
def neglog(v):
    # -log(1-v)/v
    assert 0<=v.l<=v.h<=U//8
    t=I(0,2*U)
    for j in range(28,0,-1):t=I(1)/j+v*t
    return t

def upper(l,x,smallK,N=None):
    w=l*x
    D=(l*(1-w)).sqrt()
    d,e=(l*x/D,D/l) if smallK else (D/l,l*x/D)
    H=(d+e)
    X=I(27)/10+e/2-3*d/10
    Y=I(27)/10-e*e-13*d/20
    c=(15250+11750*e-1500*e*e-10000*d*e-10300*d*d
       -({1:820,2:85}.get(l,0) if smallK else 0))/100000
    s=X*H
    V=discount(Y*H)
    # 1/k and 1/M in either order.
    r=I(1)/l
    r2=x/(1-w)
    upperH=I(1)/2-(r+r2-x)/12+(r**3+r2**3)/120
    goal=discount(upperH+c*(X+Y-e*upperH))
    if smallK:
        q=discount(w*s)
        p=w+(1-w)*V
    else:
        q=1-w*(1-V)
        p=discount((1-w)*s)
    if N:
        assert x.l*N<=U<=x.h*N
        m=N-l
        # Each event is evaluated directly by its exact combinatorial count.
        # Enclose the powers with a single quotient, avoiding loss of scale
        # for rare paths whose binomial coefficients are large.
        upper=0
        for j,k,a,b,t in [(l,m,w,1-w,q),(m,l,1-w,w,p)]:
            top=a.h**j
            for i in range(k):
                upper+=up(comb(j+i-1,i)*top*t.h**(k-i),U**(N-1))
                top*=b.h
        return goal.l-upper
    K=I(l**l)/factorial(l)
    for j in range(1,l+1):K=K*(1-j*x)
    if smallK:
        arg=l*((1-w)*s*rel(w*s)-1)
        lead=discount(l*s*(1-w))
    else:
        arg=-l*V/q
        v=w*(1-V)
        lead=discount(l*(1-w)*(1-V)*neglog(v))
    assert max(abs(arg.l),abs(arg.h))<=6*U
    term=result=I(1)
    for i in range(1,41):
        term=term*arg*(1-(l+i)*x)*(l+i-1)/(i*(l+i))
        result=result+term
    # Absolute tail bounded by twice the 41st exponential majorant term.
    err=up(2*U*6**41,factorial(41))
    result=result+I(-err,err)
    a=discount(l*(1-w)*neglog(w))
    other=I(0)
    for r in range(l):
        term=a*p**(l-r)
        for j in range(r):
            term=term*l*(1-(l-j)*x)/(j+1)
        other=other+term
    return goal.l-(result*K*lead+other).h

def verify(l,smallK):
    start=l+(2 if smallK else 5)
    for n in range(start,128):
        assert upper(l,I(1)/n,smallK,n)>0,(l,smallK,n)
    stack=[I(0,U//128)]
    count=0
    while stack:
        x=stack.pop()
        if upper(l,x,smallK)>0:
            count+=1
            continue
        mid=(x.l+x.h)//2
        assert x.h-x.l>=U//2**30,(l,smallK,x.l,x.h)
        stack.extend((I(x.l,mid),I(mid,x.h)))
    print('k' if smallK else 'M',l,128-start,'direct pairs and',count,'intervals through infinity',flush=True)
    return 128-start,count

if __name__=="__main__":
    result=[verify(l,b) for b in [True,False] for l in (range(1,5) if b else range(2,6))]
    print('Small budget totals',tuple(map(sum,zip(*result))))
